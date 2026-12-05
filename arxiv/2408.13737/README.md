# Special Values of Derivatives of Certain $L$-Functions (`arXiv:2408.13737`)

Lean 4 formalization of Tapas Chatterjee and Sonika Dhillon, *"Special values of derivatives of certain $L$-functions"* (`arXiv:2408.13737`, `main.tex`).

**Scope & Axiom Notice.** All proofs are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4 (`Theorem 4.3`) passes `Complex.WeakSchanuelConjecture` (`PaperLib/NumberTheory/Transcendental/WeakSchanuel.lean`) as an explicit `Prop` hypothesis. Furthermore, **five key compiled results** in the source preprint (**Theorem 1.2**, **Corollary 1.3**, **Proposition 2.2**, **Proposition 2.3**, and **Remark 3.1**) are **false** under all stated hypotheses and are formally **refuted** (with non-vacuity witnesses and sharp valid special cases proved) rather than assumed or proved; several minor discrepancies in other results are counterexampled and formally repaired (see [Formalization Notes](#formalization-notes)).

## Formalization Notes

Formalization notes and clarifications for Tapas Chatterjee and Sonika Dhillon, *"Special values of derivatives of certain $L$-functions"* (`arXiv:2408.13737`, `main.tex`). All counterexamples, disproofs, and amended statements below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2408_13737/`.

---

### Refuted Key Results

1. **Proposition 2.2 (`main.tex:373-412`, `arXiv:2408.13737`) — Pei–Feng cyclotomic unit criterion**
   - **Note**: For composite $m \not\equiv 2 \pmod{4}$, the claimed necessary and sufficient condition `(I)`–`(V)` (attributed to Pei–Feng 1980) for multiplicative independence of $\{(1 - \zeta_m^h)/(1 - \zeta_m) : (h,m)=1,\, 2 \le h < m/2\}$ is false in **both** directions:
     - **Backward failure ($m = 84$, Condition `(IV, 1)`)**: $m = 84 = 4 \cdot 3 \cdot 7$ satisfies `PeiFengCondIV 84` (`2` is primitive mod `3` and semi-primitive mod `7`; `3` is primitive mod `14` and `7` is semi-primitive mod `6`), yet the even Dirichlet character induced from $\chi_4 \cdot (\cdot/7)$ modulo `28` satisfies $\chi(3) = 1$, producing a nontrivial multiplicative relation (`not_prop3CyclotomicUnitsIndependent_84`).
     - **Backward failure ($m = 204$, Condition `(IV, 2)`)**: $m = 204 = 4 \cdot 17 \cdot 3$ satisfies `PeiFengCondIV 204` ($17 \equiv 1$, $3 \equiv 3 \pmod{4}$), yet the quadratic character modulo `17` satisfies $(2/17) = 1$, yielding a nontrivial multiplicative relation (`not_prop3CyclotomicUnitsIndependent_204`).
     - **Forward failure ($m = 21$)**: $m = 21 = 3 \cdot 7$ fails all conditions `(I)`–`(V)` (since $3 \equiv 7 \equiv 3 \pmod{4}$, Condition `(III, 1)` applies and requires both to be semi-primitive roots, whereas $3^3 \equiv -1 \not\equiv 1 \pmod{7}$ gives `3` order $6 = \phi(7)$ mod `7`—primitive rather than semi-primitive—while $7 \equiv 1 \pmod{3}$ has order $1 = \phi(3)/2$ and is semi-primitive mod `3`), yet all nontrivial even Dirichlet characters mod `21` have $L'(0, \chi) \neq 0$, so the cyclotomic units mod `21` are multiplicatively independent (`prop3CyclotomicUnitsIndependent_21`).
   - **Formalization**: `Papers.arxiv_2408_13737.prop3_refuted`, `satisfiesPeiFengProp3_84`, `not_prop3CyclotomicUnitsIndependent_84`, `satisfiesPeiFengProp3_204`, `not_prop3CyclotomicUnitsIndependent_204`, `not_satisfiesPeiFengProp3_21`, `prop3CyclotomicUnitsIndependent_21`, and non-vacuity `nonvacuity_prop3_cond_IV` in `Papers/arxiv_2408_13737/RefutedProp3.lean`.

2. **Proposition 2.3 (`main.tex:418-426`, `arXiv:2408.13737`) — $\overline{\mathbb{Q}}$-linear independence of $\log(2\sin(a\pi/q)), \pi, \log 2$**
   - **Note**: Because Proposition 2.3 relies on the refuted Pei–Feng conditions (and adds $2p^n$ and $2m$ clauses that allow induced characters from $p$ or $m$ to vanish at $p = 2$ or another prime factor), both directions fail:
     - **Backward failure at $q = 34 = 2 \cdot 17$** (clause (b)): $(2/17) = 1$ forces $L'(0, (\cdot/17)_{34}) = 0$, giving a nontrivial $\mathbb{Q}$-linear relation among $\log(2\sin(a\pi/34))$ (`prop4_counterexample_34`).
     - **Backward failure at $q = 84$ and $q = 204$** (clause (c)): `prop4_counterexample_84`, `prop4_counterexample_204`.
     - **Backward failure at $q = 102 = 2 \cdot 51$** (clause (d)): $51 = 3 \cdot 17$ satisfies `PeiFengCondIII 51`, yet $(2/17) = 1$ produces a $\mathbb{Q}$-linear relation mod `102` (`prop4_counterexample_102`).
     - **Forward failure at $q = 21$**: `¬ Prop4Cond 21`, yet $\pi, \log 2, \log(2\sin(2\pi/21)), \log(2\sin(4\pi/21)), \log(2\sin(5\pi/21)), \log(2\sin(8\pi/21)), \log(2\sin(10\pi/21))$ are linearly independent over $\overline{\mathbb{Q}}$ (`prop4_counterexample_21`).
   - **Note on self-reference**: `main.tex:423-424` prints `"proposition 2.3"` instead of Proposition 2.2.
   - **Formalization**: `Papers.arxiv_2408_13737.prop4_refuted`, `linearIndependent_prop4Basis_iff_arcsin`, counterexamples at `34, 84, 204, 102, 21`, and non-vacuity `nonvacuity_prop4_cond_b_d` in `Papers/arxiv_2408_13737/RefutedProp4.lean`.

3. **Theorem 1.2 (`main.tex:246-255`, `arXiv:2408.13737`)**
   - **Note**: Relying on Proposition 2.2 and Proposition 2.3, the general equivalence $L'(0, f) = 0 \iff f$ is constant on units fails at $q = 84$ and $q = 204$: the induced quadratic characters yield non-constant even algebraic-valued Dirichlet-type functions with $L'(0, \Phi) = 0$. Separately, the literal piecewise display at `main.tex:249-254` omits $q/2 < a < q$ ($f(a) = c$ only for $1 \le a \le q/2$), violating evenness whenever $q \ge 3$ and $c \neq 0$.
   - **Formalization**: `Papers.arxiv_2408_13737.thm1_refuted`, `thm1_witness_84`, `thm1_witness_204`, `not_even_literal_piecewise_THM1`, and non-vacuity `nonvacuity_even_dirichletType_algebraicValued`. The sound criterion for non-prime-powers $q \ge 3$ where every nontrivial even Dirichlet character satisfies $L'(0, \chi) \neq 0$ is proved in `thm1_of_dirichlet_nonvanishing` and instantiated at $q = 12, 15, 21$ in `thm1_valid_moduli` (`Papers/arxiv_2408_13737/DirichletNonvanishing.lean`).

4. **Corollary 1.3 (`main.tex:257-259`, `arXiv:2408.13737`)**
   - **Note**: Both through its dependence on Theorem 1.2 ($q = 84, 204$) and literally when "non constant" includes `0` at non-units ($1_{\mathrm{units}}$ mod `12` satisfies $L'(0, 1_{\mathrm{units}}) = 0$, which is not transcendental even though $1_{\mathrm{units}}(0) = 0 \neq 1 = 1_{\mathrm{units}}(1)$), the equivalence "$L'(0, f)$ is transcendental iff $f$ is non-constant" fails.
   - **Formalization**: `Papers.arxiv_2408_13737.cor1_refuted`, `cor1_witness_84`, `cor1_witness_204`, and `cor1_literal_nonconst_witness_12` (`Papers/arxiv_2408_13737/RefutedClassification.lean`).

5. **Remark 3.1 (`main.tex:498-500`, `arXiv:2408.13737`)**
   - **Note**: Literally asserts that *every* $q$ failing Proposition 2.2 admits infinitely many non-constant even Dirichlet-type functions with $L'(0, f) = 0$. This fails literally at prime $q = 3$ (where $L'(0, \Phi) = -\Phi(1)\log(2\sin(\pi/3)) = 0 \implies \Phi = 0$, with or without algebraic values), and fails even when restricted to composite $q \not\equiv 2 \pmod{4}$ algebraic-valued functions at $q = 21$ (since `thm1_valid_moduli` forces $L'(0, \Phi) = 0 \implies$ constant on units).
   - **Formalization**: `Papers.arxiv_2408_13737.remark_main499_refuted_literal` and `remark_main499_refuted_composite_algebraicValued` (`Papers/arxiv_2408_13737/RefutedClassification.lean`).

---

### Repaired Source Discrepancies

1. **Missing $\Gamma$ and $q = 2$ boundary in Eqs. (4), (6), (13), and (16) (`main.tex:224-235, 460-462, 489-491`)**
   - `main.tex:226` writes $\log(1 - a/q)$ instead of $\log(\Gamma(1 - a/q))$ (which appears correctly at `main.tex:454`).
   - For $q = 2$, the pairing $a \leftrightarrow q - a$ fixes $a = 1$, so $L'(0, \Phi) = -\Phi(1)\log(2)/2$, whereas Eqs. (6), (13), and (16) omit the $1/2$ factor and give $-\Phi(1)\log 2$.
   - **Formalization**: `eq_8eq8_q_ge_three`, `eq_8eq9_q_ge_three`, $q = 2$ counterexample `counterexample_8eq9_mod_two`, and sharp $q \ge 2$ formula `deriv_LFunction_zero_of_even_dirichletType_ge_two` (`Papers/arxiv_2408_13737/Defs.lean`).

2. **Modulus $q \ge 2$ and $f(0) = 0$ condition in Gun–Murty–Rath (Theorem 1.1 & note, `main.tex:241-244`)**
   - For $q = 1$, `IsDirichletType Φ` is vacuous at $0 = 1 \in (\mathbb{Z}/1\mathbb{Z})^\times$, giving $L'(0, \Phi) = -\Phi(0)\log(2\pi)/2$ (`deriv_LFunction_zero_modOne`).
   - For general even algebraic-valued functions (`main.tex:244`), omitting $f(0) = 0$ gives e.g. $L'(0, 1_{0 \pmod 2}) = -\frac{1}{2}\log \pi$ (`deriv_LFunction_zero_modTwo_even_indicator`).
   - **Formalization**: `gun_murty_rath_dirichletType` (`2 ≤ q`) and `gun_murty_rath_apply_zero_eq_zero` (`Φ 0 = 0`, all `q ≥ 1`) in `Papers/arxiv_2408_13737/Defs.lean`.

3. **Fixed-modulus obstructions in Corollary 1.5 (`main.tex:271-274`)**
   - For a *fixed* modulus $q > 1$, $L'(0, \Phi)$ cannot vanish for nonzero even algebraic-valued Dirichlet-type $\Phi$ when $q$ is a prime power (Theorem 1.4, e.g. $q = 3, 4$), and cannot be transcendental at $q = 6$ ($L'(0, \Phi) = 0$ identically).
   - **Formalization**: `deriv_LFunction_zero_mod_six` and `cor2_fixed_modulus_counterexamples` document the obstructions; `cor2_fixed_modulus_repaired` proves the fixed-modulus dichotomy for every composite $q \neq 6$, and `cor2_varying_modulus` proves the varying-modulus dichotomy (`Papers/arxiv_2408_13737/PrimePower.lean`).

4. **Non-existence of integer primitive roots modulo $q$ in Theorem 1.7 (`main.tex:283-291`)**
   - `main.tex:290` specifies `"where a is any primitive root modulo q"`, whereas `(ZMod q)ˣ` is never cyclic when $q$ has two distinct odd prime divisors (`not_isCyclic_units_zmod_of_two_odd_primes`, `not_isPrimitiveRootMod_of_two_odd_primes`, `not_isPrimitiveRootMod_155`), and `main.tex:307` (inside Remark 1.6) immediately substitutes a primitive $q$-th root of unity $a = \zeta_q \in \mathbb{C}$.
   - **Formalization**: Repaired for $\zeta_q = e^{2\pi i/q}$ in `ramachandra_thm` and arbitrary primitive $q$-th roots of unity $\zeta \in \mathbb{C}$ in `ramachandra_thm_primitiveRoot` (`Papers/arxiv_2408_13737/Ramachandra.lean`).

5. **Failure of Proposition 2.4 (`main.tex:430-434`) at $q = 2^n$ ($n \ge 3$)**
   - The claimed equivalence `"iff q is a prime power or q = 6"` fails whenever $q = 2^n$ with $n \ge 3$ (first at $q = 8$): since $\sum_{(a, 2^n)=1,\, 1 \le a < 2^{n-1}} \log(2\sin(a\pi/2^n)) = \frac{1}{2}\log 2$, including $\log 2$ creates a rational linear dependence (`prop5_counterexample_mod_eight`, `prop5_not_iff_isPrimePow_or_six`).
   - **Formalization**: Repaired with $\log 2$ included for odd prime powers and $q \in \{2, 4, 6\}$ (`prop5_repaired_with_log_two`), and without $\log 2$ for all prime powers $q = p^n$ including $2^n$ (`prop5_repaired_halfCoprimeSet`, `prop5_repaired_pi_halfCoprimeSet`) in `Papers/arxiv_2408_13737/PrimePower.lean`.

6. **Sign discrepancy in Eq. (15) (`main.tex:472`)**
   - `main.tex:472` omits the leading minus sign in $L'(0, f) = -\sum_{2 \le a < q/2,\, (a,q)=1} (f(a) - f(1))\log(2\sin(a\pi/q))$, refuted at $q = 12$ by $\Phi = 1_{\pm 5}$ (`counterexample_8eq21_sign`) and proved with the minus sign in `eq_8eq21` (`Papers/arxiv_2408_13737/DirichletNonvanishing.lean`).

7. **Missing `IsAlgebraicValued` in Theorem 4.1 (`main.tex:505-507`)**
   - Dropping algebraic values yields counterexamples such as `counterexampleFun5` mod `5` (`thm4_1_unrestricted_counterexample`). Restoring `IsAlgebraicValued` makes the equivalence hold for all prime powers $q = p^k$ (`thm4_1_repaired_algebraicValued`).

8. **Missing `IsAlgebraicValued`, vacuous `AlgebraicIndependent`, and conditional nature of Theorem 4.3 (`main.tex:540-542`)**
   - Without `IsAlgebraicValued`, `counterexampleFun5` gives an algebraically independent function with $L'(0, \Phi) = 0$ (`thm4_3_unrestricted_counterexample`).
   - Conversely, every finite family of algebraic-valued functions `ZMod q → ℂ` satisfies a nonzero polynomial relation over $\mathbb{Q}$ (`thm4_3_impossibility_algebraicValued_algebraicIndependent`), rendering the literal combination vacuously true (`¬ AlgebraicIndependent ℚ f`).
   - Replacing algebraic independence of $f_i$ by $\overline{\mathbb{Q}}$-linear independence (`LinearIndependent (integralClosure ℚ ℂ) f`) together with `IsAlgebraicValued` and `Complex.WeakSchanuelConjecture` yields the sharp theorem proved in `thm4_3_repaired_algebraic_of_weakSchanuel` and `thm4_3_repaired_of_weakSchanuel`, with non-vacuity verified in `thm4_3_nonvacuity` (`Papers/arxiv_2408_13737/WeakSchanuelConsequences.lean`).
   - (Minor cross-reference typo at `main.tex:488` cites `"Theorem 1.2"` for Eq. (16) instead of Eq. (6) / Eq. (13).)

## Source & Attribution

- **Title**: *Special values of derivatives of certain $L$-functions*
- **Author(s)**: Tapas Chatterjee, Sonika Dhillon
- **Copyright**: Copyright © 2024 Tapas Chatterjee, Sonika Dhillon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.13737 (`arXiv:2408.13737`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Under our formalization of the source preprint (`arXiv:2408.13737`), the following five compiled claims are refuted under all standing and local hypotheses using standard Lean axioms alone; details appear in [Formalization Notes](#formalization-notes):

1. **Proposition 2.2** (`main.tex:373-412`, `arXiv:2408.13737`): refuted by `Papers.arxiv_2408_13737.prop3_refuted` ([Formalization Notes](#formalization-notes)). Both directions of Pei–Feng's equivalence fail: the backward direction fails at `m = 84` (`Papers.arxiv_2408_13737.satisfiesPeiFengProp3_84` and `Papers.arxiv_2408_13737.not_prop3CyclotomicUnitsIndependent_84`) and `m = 204` (`Papers.arxiv_2408_13737.satisfiesPeiFengProp3_204` and `Papers.arxiv_2408_13737.not_prop3CyclotomicUnitsIndependent_204`), and the forward direction fails at `m = 21` (`Papers.arxiv_2408_13737.not_satisfiesPeiFengProp3_21` and `Papers.arxiv_2408_13737.prop3CyclotomicUnitsIndependent_21`), with standing-hypothesis non-vacuity `Papers.arxiv_2408_13737.nonvacuity_prop3_cond_IV`. Downstream results not formalized (depend on refuted Proposition 2.2): **Proposition 2.3** (`main.tex:418-426`) and **Theorem 1.2** (`main.tex:246-255`), both of which are independently refuted below (**Remark 3.1** is likewise independently refuted, whereas **Theorem 1.7** and the `q = 155` example in **Remark 1.6** are formally proved independently of Proposition 2.2).

2. **Proposition 2.3** (`main.tex:418-426`, `arXiv:2408.13737`): refuted by `Papers.arxiv_2408_13737.prop4_refuted` ([Formalization Notes](#formalization-notes)), with exact equivalence to the literal `arcsin` filtering proved in `Papers.arxiv_2408_13737.linearIndependent_prop4Basis_iff_arcsin`. Backward failures occur across clauses (b), (c), and (d) (`Papers.arxiv_2408_13737.prop4_counterexample_34`, `Papers.arxiv_2408_13737.prop4_counterexample_84`, `Papers.arxiv_2408_13737.prop4_counterexample_204`, `Papers.arxiv_2408_13737.prop4_counterexample_102`), and a forward failure occurs at `q = 21` (`Papers.arxiv_2408_13737.prop4_counterexample_21`), with non-vacuity `Papers.arxiv_2408_13737.nonvacuity_prop4_cond_b_d`. Downstream results not formalized (depend on refuted Proposition 2.3): **Theorem 1.2** (`main.tex:246-255`), whose general equivalence is independently refuted below.

3. **Theorem 1.2** (`main.tex:246-255`, `arXiv:2408.13737`): refuted by `Papers.arxiv_2408_13737.thm1_refuted` ([Formalization Notes](#formalization-notes)) via explicit witnesses `Papers.arxiv_2408_13737.thm1_witness_84` (`q = 84`) and `Papers.arxiv_2408_13737.thm1_witness_204` (`q = 204`), refuting both the `IsConstOnUnits` formulation and the half-interval piecewise formula (`Papers.arxiv_2408_13737.not_even_literal_piecewise_THM1`), with standing-hypothesis non-vacuity `Papers.arxiv_2408_13737.nonvacuity_even_dirichletType_algebraicValued` and `Papers.arxiv_2408_13737.nonvacuity_prop3_cond_IV`; valid non-prime-power instances under Dirichlet non-vanishing are proved in `Papers.arxiv_2408_13737.thm1_of_dirichlet_nonvanishing` and `Papers.arxiv_2408_13737.thm1_valid_moduli` (`q = 12, 15, 21`). Downstream results not formalized (depend on refuted Theorem 1.2): **Corollary 1.3** (`main.tex:257-259`), which is itself refuted below (**Corollary 1.5** at `main.tex:271-274` cites Theorem 1.2 in prose at `main.tex:270` without depending on the refuted equivalence and is formally proved and repaired directly in `Papers/arxiv_2408_13737/PrimePower.lean`).

4. **Corollary 1.3** (`main.tex:257-259`, `arXiv:2408.13737`): refuted by `Papers.arxiv_2408_13737.cor1_refuted` ([Formalization Notes](#formalization-notes), covering both `IsConstOnUnits` and literal non-constancy, both with and without `IsAlgebraicValued`), via `Papers.arxiv_2408_13737.cor1_witness_84`, `Papers.arxiv_2408_13737.cor1_witness_204`, and literal witness `Papers.arxiv_2408_13737.cor1_literal_nonconst_witness_12` ($1_{\mathrm{units}}$ at `q = 12`). Downstream results not formalized (depend on refuted Corollary 1.3): None.

5. **Remark 3.1** (`main.tex:498-500`, `arXiv:2408.13737`): refuted literally at prime `q = 3` by `Papers.arxiv_2408_13737.remark_main499_refuted_literal` ([Formalization Notes](#formalization-notes), both with and without `IsAlgebraicValued`, and both for `IsConstOnUnits` and literal non-constancy), and on composite algebraic-valued functions at `q = 21` by `Papers.arxiv_2408_13737.remark_main499_refuted_composite_algebraicValued`. Downstream results not formalized (depend on refuted Remark 3.1): None.

## Sound Results & Repaired Discrepancies

- **Equations (1)–(6) (`main.tex:177-235`)**: `eq_8eq5_lSeries`, `eq_8eq5_hurwitz`, `eq_8eq6`, `eq_8eq7`, repaired `eq_8eq8_q_ge_three` (fixing missing $\Gamma$ in $\log(1 - a/q)$), `eq_8eq9_q_ge_three`, `q = 2` midpoint counterexample `counterexample_8eq9_mod_two`, and `q ≥ 2` repair `deriv_LFunction_zero_of_even_dirichletType_ge_two`.
- **Gun–Murty–Rath Dichotomy (Theorem 1.1 & note, `main.tex:241-244`)**: `gun_murty_rath_dirichletType` (`q ≥ 2`), `gun_murty_rath_apply_zero_eq_zero` (with `Φ 0 = 0`), plus boundary evaluations `deriv_LFunction_zero_modOne` and `deriv_LFunction_zero_modTwo_even_indicator`.
- **Theorem 1.4 (`main.tex:262-264`)**: proved unconditionally for every prime power $q = p^n$ ($n \ge 1$, including $q = 2$) in `thm2`, `thm2_of_isPrimePow`, and `thm2_periodic`.
- **Corollary 1.5 (`main.tex:271-274`)**: fixed-modulus obstructions at prime powers and `q = 6` (`deriv_LFunction_zero_mod_six`, `cor2_fixed_modulus_counterexamples`), sharp fixed-modulus repair for composite `q ≠ 6` (`cor2_fixed_modulus_repaired`), and varying-modulus dichotomy (`cor2_varying_modulus`).
- **Theorem 1.7 (Ramachandra) and Remark 1.6 (`q = 155` example, `main.tex:279-341`)**: formalization note on `"primitive root modulo q"` in Theorem 1.7 (`not_isCyclic_units_zmod_of_two_odd_primes`, `not_isPrimitiveRootMod_of_two_odd_primes`, `not_isPrimitiveRootMod_155`), repaired cyclotomic-unit dependence (`ramachandra_thm`, `ramachandra_thm_primitiveRoot`), `q = 155` computations in Remark 1.6 (`orderOf_five_mod_31`, `not_satisfiesPeiFengProp3_155`, `chi0Mod5`, `chi155`, `card_quotient_units_155`, `deriv_LFunction_zero_chi155`, `sum_chi155_openHalfCoprimeSet`, Eqs. (7)–(10)), and infinite vanishing non-constant family (`exists_infinitely_many_non_const_deriv_LFunction_zero_155`).
- **Proposition 2.1 (`main.tex:362-365`)**: `baker_prop1`.
- **Proposition 2.4 (`main.tex:430-434`)**: `q = 8 = 2^3` counterexample (`prop5_counterexample_mod_eight`, `prop5_not_iff_isPrimePow_or_six`), adjusted formulation with `log 2` (`prop5_repaired_with_log_two`: odd prime powers and `q ∈ {2, 4, 6}`), and half-interval repairs without `log 2` (`prop5_repaired_halfCoprimeSet`, `prop5_repaired_pi_halfCoprimeSet`).
- **Section 3.1 (Eqs. (11)–(15), `main.tex:448-473`)**: `eq_8eq17`, `eq_8eq18_q_ge_three`, `eq_8eq20`, repaired `eq_8eq21` / `eq_8eq21_sub`, and `q = 12` sign counterexample `counterexample_8eq21_sign`.
- **Section 4 (`main.tex:505-542`)**: unrestricted `q = 5` counterexamples (`thm4_1_unrestricted_counterexample`, `thm4_3_unrestricted_counterexample`), impossibility of algebraic independence for algebraic-valued families (`thm4_3_impossibility_algebraicValued_algebraicIndependent`), amended Theorem 4.1 (`thm4_1_repaired_algebraicValued`), Conjecture 4.2 equivalence (`conjecture4_2_iff_weakSchanuelConjecture`), and amended Theorem 4.3 (`thm4_3_repaired_algebraic_of_weakSchanuel`, `thm4_3_repaired_of_weakSchanuel`, `thm4_3_nonvacuity`).

## Open Conjecture Hypothesis

`Complex.WeakSchanuelConjecture` (defined in [WeakSchanuel.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Transcendental/WeakSchanuel.lean) and proved equivalent to Conjecture 4.2 in `conjecture4_2_iff_weakSchanuelConjecture`) is passed explicitly as a `Prop` parameter `(hWS : Complex.WeakSchanuelConjecture)` to:
- `Papers.arxiv_2408_13737.thm4_3_repaired_algebraic_of_weakSchanuel`
- `Papers.arxiv_2408_13737.thm4_3_repaired_algebraic_of_isPrimePow_of_weakSchanuel`
- `Papers.arxiv_2408_13737.thm4_3_repaired_of_weakSchanuel`
- `Papers.arxiv_2408_13737.thm4_3_nonvacuity`

## Module Map

- **Paper root**: [Papers/arxiv_2408_13737.lean](Papers/arxiv_2408_13737/)
- **Definitions, Eqs. (1)–(6), Gun–Murty–Rath, Baker, Pei–Feng**: [Papers/arxiv_2408_13737/Defs.lean](Papers/arxiv_2408_13737/Defs.lean)
- **Section 3 identities and Dirichlet non-vanishing criterion (`q = 12, 15, 21`)**: [Papers/arxiv_2408_13737/DirichletNonvanishing.lean](Papers/arxiv_2408_13737/DirichletNonvanishing.lean)
- **Proposition 2.4, Theorem 1.4, and Corollary 1.5**: [Papers/arxiv_2408_13737/PrimePower.lean](Papers/arxiv_2408_13737/PrimePower.lean)
- **Ramachandra's theorem, `q = 155` example, and infinite family**: [Papers/arxiv_2408_13737/Ramachandra.lean](Papers/arxiv_2408_13737/Ramachandra.lean)
- **Refutation of Proposition 2.2 (`m = 84, 204, 21`)**: [Papers/arxiv_2408_13737/RefutedProp3.lean](Papers/arxiv_2408_13737/RefutedProp3.lean)
- **Refutation of Proposition 2.3 (`q = 34, 84, 204, 102, 21`)**: [Papers/arxiv_2408_13737/RefutedProp4.lean](Papers/arxiv_2408_13737/RefutedProp4.lean)
- **Refutation of Theorem 1.2, Corollary 1.3, and Remark 3.1**: [Papers/arxiv_2408_13737/RefutedClassification.lean](Papers/arxiv_2408_13737/RefutedClassification.lean)
- **Section 4 under `Complex.WeakSchanuelConjecture`**: [Papers/arxiv_2408_13737/WeakSchanuelConsequences.lean](Papers/arxiv_2408_13737/WeakSchanuelConsequences.lean)
- **Formalization notes**: [Formalization Notes](#formalization-notes)
- **New `PaperLib` library modules**:
  - [WeakSchanuel.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Transcendental/WeakSchanuel.lean)
  - [SineProduct.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Cyclotomic/SineProduct.lean)
  - [DirichletZeroDeriv.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/LSeries/DirichletZeroDeriv.lean)

## Verification

Verified on a single frozen commit via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module` (confirming only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).
