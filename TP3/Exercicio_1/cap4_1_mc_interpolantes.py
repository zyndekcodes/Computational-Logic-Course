import marimo

__generated_with = "0.26.0"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo
    import z3

    return mo, z3


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # Capítulo 4 (1ª parte) — *Model-checking* com interpolantes e invariantes

    Este notebook implementa o algoritmo da secção *"Model-Checking usando interpolantes e invariantes"*.
    Dado um SFOTS $\Sigma\equiv\langle X,I,T,E\rangle$ com $\mathsf{SAT}(I\land E)=\emptyset$, quer-se provar que
    $Q_{n,m}\equiv R_n\land(X_n=Y_m)\land U_m$ é insatisfazível para todos os $n,m$. O algoritmo assenta em

    > **Resultado.** Se $C$ é invariante de $T$ e, para um par $(n,m)$, $R_n\to C(X_n)$ e $U_m\to\neg C(Y_m)$
    > são tautologias, então $Q_{n',m'}$ é insatisfazível para todos $n'\ge n$ e $m'\ge m$.

    (Prova: por indução, todos os $R_{n'}$ ficam contidos em $C$; como $\neg C$ é invariante de $B\equiv T^{-1}$,
    todos os $U_{m'}$ ficam contidos em $\neg C$; logo nunca se intersectam.)

    ### O algoritmo

    1. $n=m=0$, $R_0\equiv I$, $U_0\equiv E$.
    2. Se $Q_{n,m}$ é satisfazível: **unsafe**.
    3. Senão, $C\leftarrow$ interpolante de $\big(A\equiv R_n\land(X_n=Y_m),\;B\equiv U_m\big)$; tem-se $R_n\to C(X_n)$ e $U_m\to\neg C(Y_m)$.
    4. Se $C(X_n)\land T(X_n,X_{n+1})\land\neg C(X_{n+1})$ é `unsat`, $C$ é invariante: **safe**.
    5. Senão procura-se um majorante $S\supseteq C$ invariante e disjunto de $U_m$ (rotina abaixo); se existir: **safe**.
    6. Senão incrementa-se **um** dos índices ($R_{n+1}\equiv R_n\land T(X_n,X_{n+1})$ ou
       $U_{m+1}\equiv U_m\land B(Y_m,Y_{m+1})$) e volta-se a 2.

    **Rotina do majorante (passo 5).**
    (a) $S\leftarrow C$;
    (b) $A\equiv S(X_n)\land T(X_n,Y_m)$; se $A\land U_m$ é `sat`, a rotina falha;
    (c) $C^*(Y_m)\leftarrow$ interpolante de $(A,U_m)$;
    (d) se $C^*\land\neg S$ é `unsat`, $S$ é invariante — sucesso;
    (e) senão $S\leftarrow S\lor C^*$ e volta-se a (b). Como pode não terminar, impõe-se um limite de iterações.
    """)
    return


@app.cell
def _(z3):
    def free_vars(fml):
        seen, vs = set(), set()

        def fv(f):
            if f in seen:
                return
            seen.add(f)
            if z3.is_app(f):
                if f.num_args() == 0 and f.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                    vs.add(f)
                for ch in f.children():
                    fv(ch)
            elif z3.is_quantifier(f):
                fv(f.body())

        fv(fml)
        return vs

    def tem_quantificadores(f):
        if z3.is_quantifier(f):
            return True
        return z3.is_app(f) and any(tem_quantificadores(ch) for ch in f.children())

    def simplifica(f, timeout=10_000):
        """Elimina quantificadores (se houver) e simplifica no contexto."""
        if not tem_quantificadores(f):
            return z3.simplify(f)       # atenção: a tática qe2 devolve [] (True!) para fórmulas sem quantificadores
        g = z3.Goal()
        g.add(f)
        t = z3.TryFor(z3.OrElse(z3.Then("qe2", "ctx-solver-simplify"),
                                z3.Then("qe", "ctx-solver-simplify"),
                                z3.Tactic("skip")), timeout)
        return z3.simplify(z3.Or([z3.And(*sg) for sg in t(g)]))

    def itp_forte(A, B):
        priv = free_vars(A) - free_vars(B)
        return simplifica(z3.Exists(list(priv), A)) if priv else simplifica(A)

    def itp_fraco(A, B):
        priv = free_vars(B) - free_vars(A)
        return simplifica(z3.Not(z3.Exists(list(priv), B) if priv else B))

    def itp_spacer(A, B, timeout=10_000):
        As, Bs = free_vars(A), free_vars(B)
        comuns = sorted(As & Bs, key=str)
        Itp = z3.Function("Itp", *([v.sort() for v in comuns] + [z3.BoolSort()]))
        C = Itp(*comuns)
        s = z3.SolverFor("HORN")
        s.set("timeout", timeout)
        s.add(z3.ForAll(list(As), z3.Implies(A, C)),
              z3.ForAll(list(Bs), z3.Implies(z3.And(C, B), z3.BoolVal(False))))
        r = s.check()
        if r != z3.sat:
            raise RuntimeError(f"o Spacer respondeu {r}")
        return simplifica(s.model().eval(C))

    INTERPOLANTES = {"mais forte (∃ de A)": itp_forte, "mais fraco (¬∃ de B)": itp_fraco, "Spacer (CHC)": itp_spacer}

    def unsat(*fs, timeout=10_000):
        s = z3.Solver()
        s.set("timeout", timeout)
        s.add(*fs)
        r = s.check()
        if r == z3.unknown:
            raise RuntimeError("o solver respondeu 'unknown'")
        return r == z3.unsat

    return INTERPOLANTES, unsat


@app.cell
def _(z3):
    class SFOTS:
        def __init__(self, X, I, T, E):
            self.X, self.I, self.T, self.E = X, I, T, E
            self._c = {}
            self.base = {v: z3.Const(v, s) for v, s in X.items()}

        def clone(self, p, i):
            """next determinístico: X_i (p = 'X') ou Y_i (p = 'Y')."""
            if (p, i) not in self._c:
                self._c[(p, i)] = {v: z3.Const(f"{p}{i}.{v}", s) for v, s in self.X.items()}
            return self._c[(p, i)]

        def em(self, f, st):
            """Instancia um predicado escrito nas variáveis base no estado st."""
            return z3.substitute(f, *[(self.base[v], st[v]) for v in self.X])

        def para_base(self, f, st):
            return z3.substitute(f, *[(st[v], self.base[v]) for v in self.X])

    def iguais(s, t):
        return z3.And([s[v] == t[v] for v in s])

    INT, BOOL = z3.IntSort(), z3.BoolSort()

    def _T_A(s, t):
        x, on, x_, on_ = s["x"], s["on"], t["x"], t["on"]
        return z3.Or(z3.And(on, x > 0, x_ == x - 1, on_ == on),
                     z3.And(on, x == 0, x_ == x, on_ == z3.Not(on)))

    def _T_euc(s, t):
        a, b, c, a_, b_, c_ = s["a"], s["b"], s["c"], t["a"], t["b"], t["c"]
        return z3.Or(z3.And(a == b, c == 0, a_ == a, b_ == b, c_ == 1),
                     z3.And(a > b, c == 0, a_ + b == a, b_ == b, c_ == 0),
                     z3.And(a < b, c == 0, b_ + a == b, a_ == a, c_ == 0),
                     z3.And(c == 1, c_ == 1, a_ == a, b_ == b))

    def _euc(E):
        return lambda: SFOTS({"a": INT, "b": INT, "c": INT},
                             lambda s: z3.And(s["a"] > 0, s["b"] > 0, s["c"] == 0), _T_euc, E)

    def _T_rel(s, t):
        # relógio de 12 horas: h ← h + 1 (mod 12) ; o alarme a liga-se às 7h
        h, a, h_, a_ = s["h"], s["a"], t["h"], t["a"]
        return z3.And(h_ == z3.If(h == 11, 0, h + 1), a_ == z3.Or(a, h_ == 7))

    SISTEMAS = {
        "Exemplo A: contador com on/off (seguro)": lambda: SFOTS(
            {"x": INT, "on": BOOL}, lambda s: z3.And(s["x"] > 0, s["on"]), _T_A,
            lambda s: z3.And(s["x"] != 0, z3.Not(s["on"]))),
        "Euclides, E: a ≤ 0 ∨ b ≤ 0 (seguro)": _euc(lambda s: z3.Or(s["a"] <= 0, s["b"] <= 0)),
        "Euclides, E: c = 1 ∧ a ≠ b (seguro)": _euc(lambda s: z3.And(s["c"] == 1, s["a"] != s["b"])),
        "Euclides, E: c = 1 ∧ a > 2 (inseguro)": _euc(lambda s: z3.And(s["c"] == 1, s["a"] > 2)),
        "Relógio com alarme, E: a ∧ h < 7 ∧ h > 0 (inseguro)": lambda: SFOTS(
            {"h": INT, "a": BOOL}, lambda s: z3.And(s["h"] == 0, z3.Not(s["a"])), _T_rel,
            lambda s: z3.And(s["a"], s["h"] < 7, s["h"] > 0)),
        "Relógio com alarme, E: h > 11 ∨ h < 0 (seguro)": lambda: SFOTS(
            {"h": INT, "a": BOOL}, lambda s: z3.And(s["h"] == 0, z3.Not(s["a"])), _T_rel,
            lambda s: z3.Or(s["h"] > 11, s["h"] < 0)),
        "Saltos +3/−2, E: x = 7 (inseguro)": lambda: SFOTS(
            {"x": INT}, lambda s: s["x"] == 0, lambda s, t: z3.Or(t["x"] == s["x"] + 3, t["x"] == s["x"] - 2),
            lambda s: s["x"] == 7),
        "Contador par x ← x + 2, E: x = 7 (seguro, mas…)": lambda: SFOTS(
            {"x": INT}, lambda s: s["x"] == 0, lambda s, t: t["x"] == s["x"] + 2, lambda s: s["x"] == 7),
    }
    return SISTEMAS, iguais


@app.cell
def _(iguais, unsat, z3):
    def model_check(sf, interpolante, estrategia="alternada", max_iter=10, max_maj=8):
        """Devolve (veredicto, certificado, registo). certificado = (S, n, m) se safe; (n, m) se unsafe."""
        X = lambda i: sf.clone("X", i)
        Y = lambda j: sf.clone("Y", j)
        reg = []

        def nota(n, m, passo, texto):
            reg.append((n, m, passo, texto))

        def itp(A, B, topo):
            return sf.para_base(interpolante(A, B), topo)

        if not unsat(sf.I(sf.base), sf.E(sf.base)):
            nota(0, 0, "0", "I ∧ E é sat: trivialmente inseguro")
            return "unsafe", (0, 0), reg
        n = m = 0
        Rn, Um = sf.I(X(0)), sf.E(Y(0))
        for it in range(max_iter):
            # passo 2
            A = z3.And(Rn, iguais(X(n), Y(m)))
            if not unsat(A, Um):
                nota(n, m, "2", f"Q_{{{n},{m}}} é sat: traço de I a E com {n + m} transições")
                return "unsafe", (n, m), reg
            # passo 3
            C = itp(A, Um, Y(m))
            nota(n, m, "3", f"C = {C}")
            # passo 4
            if unsat(sf.em(C, X(n)), sf.T(X(n), X(n + 1)), z3.Not(sf.em(C, X(n + 1)))):
                nota(n, m, "4", "C é invariante de T")
                return "safe", (C, n, m), reg
            nota(n, m, "4", "C não é invariante")
            # passo 5: rotina do majorante
            S = C
            for k in range(max_maj):
                A5 = z3.And(sf.em(S, X(n)), sf.T(X(n), Y(m)))
                if not unsat(A5, Um):
                    nota(n, m, f"5({k})", "S ∧ T ∧ U_m é sat: o majorante falha")
                    break
                Cs = itp(A5, Um, Y(m))
                if unsat(Cs, z3.Not(S)):
                    nota(n, m, f"5({k})", f"C* → S: S é invariante; S = {S}")
                    return "safe", (S, n, m), reg
                S = z3.simplify(z3.Or(S, Cs))
                nota(n, m, f"5({k})", f"S ← S ∨ C*,  C* = {Cs}")
            else:
                nota(n, m, "5", "limite de iterações do majorante")
            # passo 6
            if estrategia == "só n" or (estrategia == "alternada" and it % 2 == 0):
                Rn = z3.And(Rn, sf.T(X(n), X(n + 1)))
                n += 1
            else:
                Um = z3.And(Um, sf.T(Y(m + 1), Y(m)))
                m += 1
        return "unknown", (n, m), reg

    return (model_check,)


@app.cell
def _(INTERPOLANTES, SISTEMAS, mo):
    sis_ui = mo.ui.dropdown(options=list(SISTEMAS), value=list(SISTEMAS)[0], label="SFOTS")
    itp_ui = mo.ui.dropdown(options=list(INTERPOLANTES), value=list(INTERPOLANTES)[0], label="interpolante")
    est_ui = mo.ui.radio(options=["alternada", "só n", "só m"], value="alternada", label="índice a incrementar", inline=True)
    it_ui = mo.ui.slider(2, 20, value=16, label="máx. iterações", show_value=True)
    maj_ui = mo.ui.slider(1, 20, value=14, label="máx. iterações do majorante", show_value=True)
    mo.vstack([mo.hstack([sis_ui, itp_ui]), mo.hstack([est_ui, it_ui, maj_ui])])
    return est_ui, it_ui, itp_ui, maj_ui, sis_ui


@app.cell
def _(INTERPOLANTES, SISTEMAS, est_ui, it_ui, itp_ui, maj_ui, mo, model_check):
    sf = SISTEMAS[sis_ui.value]()
    try:
        veredicto, certificado, registo = model_check(sf, INTERPOLANTES[itp_ui.value], est_ui.value,
                                                     it_ui.value, maj_ui.value)
    except RuntimeError as _e:
        veredicto, certificado, registo = f"erro: {_e}", None, []

    def _curto(t, lim=220):
        t = " ".join(t.split())
        return t if len(t) <= lim else t[:lim] + " …"

    mo.md(f"## Resultado: **{veredicto}**\n\n| $n$ | $m$ | passo | |\n|---|---|---|---|\n"
          + "\n".join(f"| {n} | {m} | {p} | `{_curto(t)}` |" for n, m, p, t in registo))
    return certificado, sf, veredicto


@app.cell
def _(certificado, iguais, mo, sf, unsat, veredicto, z3):
    if veredicto == "safe":
        _S, _n, _m = certificado
        _Xn, _Ym = sf.clone("X", _n), sf.clone("Y", _m)
        _R = z3.And([sf.I(sf.clone("X", 0))] + [sf.T(sf.clone("X", i), sf.clone("X", i + 1)) for i in range(_n)])
        _U = z3.And([sf.E(sf.clone("Y", 0))] + [sf.T(sf.clone("Y", j + 1), sf.clone("Y", j)) for j in range(_m)])
        _p, _q = sf.clone("P", 0), sf.clone("P", 1)
        _curtos = all(unsat(z3.And([sf.I(sf.clone("X", 0))] + [sf.T(sf.clone("X", i), sf.clone("X", i + 1))
                                                               for i in range(k)]), sf.E(sf.clone("X", k)))
                      for k in range(_n + _m))
        _ok = {
            "S invariante: S ∧ T ∧ ¬S' unsat": unsat(sf.em(_S, _p), sf.T(_p, _q), z3.Not(sf.em(_S, _q))),
            f"R_{_n} → S(X_{_n})": unsat(_R, z3.Not(sf.em(_S, _Xn))),
            f"U_{_m} ∧ S(Y_{_m}) unsat": unsat(_U, sf.em(_S, _Ym)),
            f"sem traços de I a E com menos de {_n + _m} transições": _curtos,
        }
        _out = mo.md(f"""
    ### Verificação independente do certificado

    $S$ = `{_S}`

    | condição | |
    |---|---|
    """ + "\n".join(f"    | {k} | {'✅' if v else '❌'} |" for k, v in _ok.items()) + """

    As três primeiras linhas são as hipóteses do resultado (com $C\\leftarrow S$), que cobre todos os $Q_{n',m'}$ com
    $n'\\ge n$ e $m'\\ge m$. A última cobre os comprimentos menores. Como $\\mathsf{SAT}(Q_{n',m'})$ só depende de
    $n'+m'$ (notebook `cap4_1_acessibilidade.py`), isto prova $\\forall n',m'\\cdot\\mathsf{SAT}(Q_{n',m'})=\\emptyset$.
    """)
    elif veredicto == "unsafe":
        _out = mo.md("O par $(n,m)$ encontrado dá um contra-exemplo concreto: ver a tabela de $Q_{n,m}$ em "
                     "`cap4_1_acessibilidade.py`.")
    else:
        _out = mo.md("""
    ### Sem conclusão

    O algoritmo esgotou as iterações. No *contador par* o sistema é seguro, mas o invariante necessário
    ($x$ par) precisa do operador `mod`. Os interpolantes obtidos a partir de cada $Q_{n,m}$ descrevem um conjunto finito
    de pontos (o mais forte, e aqui também o do Spacer) ou excluem um conjunto finito (o mais fraco), e cada iteração
    só acrescenta mais um ponto. (O Spacer, aplicado diretamente às CHCs do sistema, encontra um invariante sem `mod`,
    $x\\ge0\\land x\\notin\\{1,3,5,7\\}$, porque o contador nunca desce:
    ver a 3ª parte.) É o fenómeno referido na *Nota* do texto: o
    processo pode não terminar.
    """)
    _out
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Comparação dos métodos

    A escolha do interpolante muda muito o comportamento:

    * o **mais forte** é $\exists\overline X_{n}\cdot R_n$ projetado no topo — o conjunto exato dos estados
      acessíveis em $n$ passos. A rotina do majorante torna-se então uma iteração para a frente do conjunto dos
      estados acessíveis; termina quando este estabiliza;
    * o **mais fraco** é a negação dos estados que atingem $E$ em exatamente $m$ passos; com $m=0$ é $\neg E$, que
      é invariante sempre que $E$ é "fechado para trás" (por exemplo no relógio com $E\equiv h>11\lor h<0$);
    * o **Spacer** devolve um interpolante intermédio, normalmente mais compacto.

    A tabela seguinte corre todos os sistemas com os três métodos (estratégia alternada, 16 iterações, 14 no majorante).
    """)
    return


@app.cell
def _(mo):
    tudo_ui = mo.ui.run_button(label="Correr todos os sistemas")
    tudo_ui
    return (tudo_ui,)


@app.cell
def _(INTERPOLANTES, SISTEMAS, mo, model_check, tudo_ui):
    mo.stop(not tudo_ui.value, mo.md("_Carregue no botão para correr a comparação._"))
    _lin = []
    for _nome, _mk in SISTEMAS.items():
        _cel = []
        for _f in INTERPOLANTES.values():
            try:
                _v, _c, _r = model_check(_mk(), _f, "alternada", 16, 14)
                _cel.append(f"{_v} ({len(_r)} passos)")
            except RuntimeError as _e:
                _cel.append(f"erro: {_e}")
        _lin.append(f"| {_nome} | " + " | ".join(_cel) + " |")
    mo.md("| SFOTS | " + " | ".join(INTERPOLANTES) + " |\n|---|---|---|---|\n" + "\n".join(_lin))
    return


if __name__ == "__main__":
    app.run()
