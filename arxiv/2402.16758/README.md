# Globalization of Partial Actions of Ordered Groupoids on Rings (`arXiv:2402.16758`)

Lean 4 formalization of Wesley G. Lautenschlaeger and Thaísa Tamusiunas, *Globalization of Partial
Actions of Ordered Groupoids on Rings* (`arXiv:2402.16758v1`, `math.RA`, 2024), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or
custom megatheorem assumptions (`lake exe axioms --module Papers.arxiv_2402_16758` depends on
`propext`, `Classical.choice`, and `Quot.sound`).

**Scope and mathematical summary**: All definitions, examples, remarks, lemmas, propositions, and
theorems in Sections 2–5 of the source paper (`arXiv:2402.16758v1`, `main.tex`) are
analyzed and formalized in `namespace Papers.arxiv_2402_16758`:
- **Verified results**:
  - Preliminaries on partial groupoid actions, partial ordered actions, local units, idempotent
    rings, action equivalence, partial skew groupoid rings $A \ltimes_\alpha \mathcal{G}$, and
    partial skew ordered groupoid rings $A \ltimes_\alpha^o \mathcal{G}$ (Section 2, Definitions 2.1
    and 2.3, Remark 2.2);
  - Standard and general restrictions, strong partial ordered actions, ordered globalizations, and
    the necessary and sufficient unitality criterion for ordered globalizations (Section 3,
    Examples 3.1, 3.4, and 3.8, Remark 3.2, Definitions 3.3 and 3.5, Theorem 3.6, and Remark 3.7);
  - Minimal ordered globalizations, pseudoproducts, repaired characterizations of pseudomultiplicative
    actions (Lemmas 4.2 and 4.4 with Remark 4.3), pseudoassociative groupoids (Definition 4.5 and
    Remark 4.6), necessity of unitality and uniqueness up to equivalence for minimal ordered
    globalizations (the sound parts of Theorem 4.7), and Example 4.8 (Section 4);
  - Proposition 5.1(i), (ii), and (iv), surjectivity of the corner $1_R T 1_R = \iota(R)$ onto the
    canonical homomorphic image, and the García–Simón equivalence of categories of unital left
    torsion-free modules for Morita contexts over idempotent rings (Subsection 5.1);
  - Inductive groupoid premorphisms, inverse semigroup premorphisms, the Ehresmann–Schein–Nambooripad
    equivalences (Definitions 5.3 and 5.5, Remark 5.4, and Theorem 5.6), partial inverse semigroup
    actions, globalizations, the induced premorphism into $\mathcal{I}(A)$ (Definitions 5.7 and 5.8,
    Lemma 5.9), the bidirectional ESN translation between partial actions of $S$ and strong
    meet-preserving partial ordered actions of $\mathbb{G}(S)$, necessity of unitality and
    uniqueness up to equivalence for inverse semigroup globalizations (the sound parts of Theorem
    5.10), and the associative partial skew inverse semigroup ring $A \ltimes_\alpha S$
    (Subsection 5.2).
- **Statement repairs and refuted claims** (see [Refuted Key Results](#refuted-key-results) and
  `## Formalization Notes` for full details):
  - Three local statement discrepancies are repaired with sharp hypotheses and accompanied by
    counterexamples to the unamended statements: Example 3.8 (`[IsDomain R]`), Lemma 4.2 / Lemma
    4.4(ii) (`PreservesIdemInf`), and Definition 5.3 / Remark 5.4(3) / Theorem 5.6(ii)
    (`IsStrongInductiveGroupoidPremorphism`).
  - Five compiled claims are formally disproved under standard Lean axioms via finite
    counterexamples satisfying all standing and local hypotheses of the paper (each paired with a
    public joint non-vacuity theorem): the universal existence direction of Theorem 4.7
    (`main.tex:508`), Proposition 5.1(iii) (`main.tex:691`), Theorem 5.2 (`main.tex:716`), the
    universal existence direction of Theorem 5.10 (`main.tex:812`), and Theorem 5.11
    (`main.tex:834`).

## Formalization Notes

This section records statement discrepancies and formalization notes encountered while translating
Wesley G. Lautenschlaeger and Thaísa Tamusiunas, *Globalization of Partial Actions of Ordered
Groupoids on Rings* (`arXiv:2402.16758v1`, `main.tex`), into Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Items 1, 2, and 5 below are local statement discrepancies (repaired with sharp hypotheses and
accompanied by concrete counterexamples to the unamended statements); items 3, 4, 6, and 7 are
compiled claims whose literal conclusions fail under the paper's standing and local hypotheses and
are shown not to hold as stated via finite counterexamples paired with non-vacuity witnesses.

---

### 1. Example 3.8 (`main.tex:386`–`410`) — Rank Hypothesis on $R$ and Display Typos

- **Source statement (`main.tex:406`–`410`)**: For an arbitrary commutative ring $R$, Example 3.8
  computes the canonical globalization $\beta'$ of the restricted action $\alpha$ from Example 3.1
  and concludes at `main.tex:410` that $\beta' \not\simeq \beta$ because
  $B_s \simeq R^2 \not\simeq R^3 \simeq B_s'$. In addition, `main.tex:407` writes
  $B_{s^{-1}}' = \{(0, a e_2 + b e_3, 0, a e_2, 0, c e_2) : a, b, c \in R\}$ (with six components
  inside $A^5$) and writes $f e_3$ instead of $f e_2$ in the fifth coordinate of $B'$.
- **Note**: For degenerate or non-IBN commutative rings (for instance $R = 0$, or an
  infinite product $R = k^{\mathbb{N}}$ where $R^2 \simeq R^3$ as rings), $R^2$ and $R^3$ can be
  isomorphic as rings. The 6-tuple for $B_{s^{-1}}'$ and $f e_3$ in $B'$ at `main.tex:407` are
  minor coordinate typos for $(0, a e_2, 0, a e_2 + b e_3, c e_2) \in A^5$ and $f e_2 \in B_e'$.
- **Formalization**: Both globalizations $\beta$ and $\beta'$ are verified for arbitrary
  `[CommRing R]` (`Papers.arxiv_2402_16758.ex1IsGlobalization_original` and
  `Papers.arxiv_2402_16758.isGlobalization_canonicalGlobalization`), and non-equivalence
  $\neg \mathrm{POActionEquiv}\,\beta\,\beta'$ is proved for every integral domain
  `[CommRing R] [IsDomain R]` in
  `Papers.arxiv_2402_16758.ex1_not_poActionEquiv_canonical_of_isDomain` by comparing the
  cardinalities of idempotents ($4$ in $R^2$ versus $8$ in $R^3$).

---

### 2. Lemma 4.2 and Lemma 4.4(ii) — Identity-Meet Preservation

- **Source statement**: Lemma 4.2 (`main.tex:434`–`476`) states that a partial ordered action
  $\alpha$ of an ordered groupoid $\mathcal{G}$ on a ring $A$ is strong ($A_{(e \mid g)} = A_e \cap
  A_g$ for all $e \le r(g)$, Definition 3.3 at `main.tex:195`) if and only if it satisfies `(PS)`:
  $\alpha_g \circ \alpha_h = \alpha_{g * h} \circ \mathrm{Id}_{A_{h^{-1}}}$ whenever $g * h$ is
  defined. Lemma 4.4(ii) (`main.tex:484`–`496`) then deduces $A_{e \wedge f} = A_e \cap A_f$ for
  identities $e, f \in \mathcal{G}_0$ from `(PS)` (`main.tex:495`).
- **Note**: At `main.tex:451`, the proof of Lemma 4.2($\Rightarrow$) writes
  "$A_{g^{-1}} \cap A_h \subseteq A_{d(g)} \cap A_{r(h)} = A_e$, since $\alpha$ is strong" for
  $e = d(g) \wedge r(h)$, implicitly assuming Lemma 4.4(ii) before proving `(PS)`. Because
  corestriction on identities only relates comparable elements ($e \le f \implies (e \mid f) = e$,
  where $A_e \subseteq A_f$ already holds by `(PO)`), `IsStrong` alone imposes no condition on
  incomparable identities $e, f$ with meet $e \wedge f$: on the 3-element discrete inductive
  groupoid $\mathcal{G} = \{\bot, e, f\}$ ($e \wedge f = \bot$, no non-identity arrows) acting
  globally and unitally on $A = \mathbb{Z}$ with $A_\bot = 0$ and $A_e = A_f = \mathbb{Z}$, $\alpha$
  is strong (`IsGlobal.isStrong`) while $A_{e \wedge f} = 0 \neq \mathbb{Z} = A_e \cap A_f$, and
  $(\alpha_e \circ \alpha_f)(1) = 1$ whereas $\alpha_{e * f} = \alpha_\bot$ has domain $A_\bot = 0$.
- **Counterexample & non-vacuity**:
  - Disproof of literal forward implication:
    `Papers.arxiv_2402_16758.exists_isStrong_not_isPseudomultiplicative_and_not_preservesIdemInf`.
  - Joint non-vacuity witness:
    `Papers.arxiv_2402_16758.nonvacuous_isStrong_preservesIdemInf`.
- **Formalization**: Condition `(PS)` (`PartialOrderedAction.IsPseudomultiplicative`) is equivalent
  to the conjunction of `PartialOrderedAction.IsStrong` and identity-meet preservation
  `PartialOrderedAction.PreservesIdemInf` ($A_{e \wedge f} = A_e \cap A_f$), proved in
  `Papers.arxiv_2402_16758.isPseudomultiplicative_iff_isStrong_and_preservesIdemInf` (with
  converse `Papers.arxiv_2402_16758.isStrong_and_preservesIdemInf_of_isPseudomultiplicative`,
  Lemma 4.4(i) `Papers.arxiv_2402_16758.PartialOrderedAction.carrier_restrict_eq_inf`, and Remark
  4.3 `Papers.arxiv_2402_16758.mem_inf_pseudoproduct_iff`). Partial ordered actions induced by
  partial inverse semigroup actions automatically satisfy both `IsStrong` and `PreservesIdemInf`
  (`Papers.arxiv_2402_16758.PartialInverseSemigroupAction.isPseudomultiplicative_toPartialOrderedAction`).

---

### 3. Theorem 4.7 (`main.tex:508`–`666`) — Existence Direction Refuted; Necessity and Uniqueness Proved

- **Source statement (`main.tex:508`–`510`)**: Let $\alpha = (A_g, \alpha_g)_{g \in \mathcal{G}}$ be
  a preunital, strong P.O. action of a pseudoassociative groupoid $\mathcal{G}$ on a ring $A$. Then
  $\alpha$ admits a minimal globalization if and only if $\alpha$ is unital; furthermore, the
  minimal globalization is unique up to equivalence.
- **Discrepancy in the existence direction**: Necessity ($\alpha$ admits a minimal globalization
  $\implies \alpha$ is unital) and uniqueness up to `POActionEquiv` hold unconditionally and are
  proved in `Papers.arxiv_2402_16758.isUnital_of_isMinimalGlobalization` and
  `Papers.arxiv_2402_16758.poActionEquiv_of_isMinimalGlobalization`. However, in the existence
  construction (`main.tex:540`–`581`), the candidate minimal carrier is defined by
  $B_g = \sum_{r(h) = r(g)} \gamma_h(\psi_{d(h)}(A_{d(h)}))$ (requiring strict equality
  $r(h) = r(g)$ as in Definition 4.1 at `main.tex:419`, rather than $r(h) \le r(g)$ as in
  Definition 3.5(iv) at `main.tex:233`), and order monotonicity `(PO)` ($g \le \ell \implies
  B_g \subseteq B_\ell$) is not verified. Consider the 6-element finite inductive (hence
  pseudoassociative) groupoid $\mathcal{G} = \{0, d, e, f, k, k^{-1}\}$ with identities
  $0 < d$, $0 < e < f$ and inverse pair $k : d \to e$, $k^{-1} : e \to d$, acting on $A = \mathbb{Z}$
  via $A_d = \mathbb{Z}$ and $A_g = 0$ for $g \neq d$. Then $\alpha$ is preunital, unital, strong,
  meet-preserving (`PreservesIdemInf`), and pseudomultiplicative (`IsPseudomultiplicative`). In any
  minimal globalization $(B, \beta)$ of $\alpha$:
  1. Every $h \in \mathcal{G}$ with $r(h) = f$ equals $f$, and $A_{d(f)} = A_f = 0$, so condition
     `(iv')` forces $B_f = 0$;
  2. By `(PO)` on $e \le f$, $B_e \subseteq B_f = 0$;
  3. Injectivity of $\varphi_d : A_d \to B_d$ and of the isomorphism
     $\beta_k : B_d = B_{k^{-1}} \simeq B_k = B_e$ sends $1 \in A_d = \mathbb{Z}$ to a nonzero
     element $\beta_k(\varphi_d(1)) \in B_e$, a contradiction.
- **Disproof & non-vacuity**:
  - Refutation theorem:
    `Papers.arxiv_2402_16758.not_forall_exists_isMinimalGlobalization_iff_isUnital`.
  - Joint non-vacuity witness:
    `Papers.arxiv_2402_16758.nonvacuous_minimalGlobalization_hypotheses`.
- **Downstream impact**: Only the universal existence direction of Theorem 5.10 (`main.tex:812`)
  invokes the existence direction of Theorem 4.7; Theorem 5.10's existence direction is also
  separately disproved on inverse semigroups (Item 6 below).

---

### 4. Proposition 5.1(iii) and Theorem 5.2 — Corner Injection and Ordered Skew Ring Morita Equivalence Refuted

- **Source statements**: Assuming $\mathcal{G}_0$ is finite, $\alpha$ is a unital P.O. action of
  $\mathcal{G}$ on $A$, and $\beta$ is a globalization of $\alpha$ on $B$ with subset inclusions
  $\varphi_e = \iota_e : A_e \hookrightarrow B_e$, Proposition 5.1 (`main.tex:684`–`702`) sets
  $R = A \ltimes_\alpha^o \mathcal{G}$ and $T = B \ltimes_\beta^o \mathcal{G}$ and states:
  (i) $T 1_R = \sum_{g \in \mathcal{G}} \overline{\beta_g(A_{d(g)}) \delta_g}$,
  (ii) $1_R T = \sum_{g \in \mathcal{G}} \overline{A_{r(g)} \delta_g}$,
  (iii) $1_R T 1_R = R$, and
  (iv) $T 1_R T = T$.
  Theorem 5.2 (`main.tex:716`–`723`) concludes that $R = A \ltimes_\alpha^o \mathcal{G}$ and
  $T = B \ltimes_\beta^o \mathcal{G}$ are Morita equivalent via García–Simón (1991, Proposition 2.6).
- **Note**: Parts (i), (ii), and (iv), idempotency of $R$ and $T$, surjectivity of the corner
  $1_R T 1_R = \iota(R)$ onto the canonical homomorphic image $\iota(R) \subseteq T$, and
  García–Simón's general Morita theorem (`Papers.arxiv_2402_16758.IdempotentMoritaContext.categoryEquiv`)
  all hold and are proved (`Papers.arxiv_2402_16758.skewMorita_left_ideal`,
  `Papers.arxiv_2402_16758.skewMorita_right_ideal`,
  `Papers.arxiv_2402_16758.embSkewOrdered_range_eq_corner`,
  `Papers.arxiv_2402_16758.skewMorita_full_ideal`,
  `Papers.arxiv_2402_16758.isIdempotentRing_skewOrderedGlobal`). However, Proposition 5.1(iii)
  cites Bagio–Paques (2012, Proposition 3.1) for unordered skew groupoid rings
  $A \ltimes_\alpha \mathcal{G} \hookrightarrow B \ltimes_\beta \mathcal{G}$. After passing to the
  ordered quotients $R = (A \ltimes_\alpha \mathcal{G}) / N_\alpha$ and
  $T = (B \ltimes_\beta \mathcal{G}) / N_\beta$ (Definition 2.3 at `main.tex:154`), $N_\beta$
  identifies $b \delta_g \sim b \delta_h$ across $g \le h$ for every $b \in B_g$, even when
  $A_g = 0$ so $N_\alpha$ imposes no corresponding relation in $R$. On the 6-element finite
  inductive groupoid $\mathcal{G} = \{0, d, u, e, k, k^{-1}\}$ ($0 \le g$ for all $g$, $u \le e$,
  and inverse pair $k : d \to u$, $k^{-1} : u \to d$) acting on $A = B = \mathbb{Z} \times
  \mathbb{Z}$ with $A_0 = A_u = A_k = A_{k^{-1}} = 0$, $A_d = \mathbb{Z} \times 0$, $A_e = 0 \times
  \mathbb{Z}$ and minimal globalization $B_0 = 0$, $B_d = B_{k^{-1}} = \mathbb{Z} \times 0$,
  $B_u = B_e = B_k = 0 \times \mathbb{Z}$ ($\beta_0 = \beta_d = \beta_u = \beta_e = \mathrm{id}$,
  $\beta_k = \beta_{k^{-1}} = \mathrm{swap}$, literal inclusions $\varphi_x = \iota_x$), the ring
  $R = A \ltimes_\alpha^o \mathcal{G}$ has $1_R \neq 0$ (since $A_0 = A_u = 0$), whereas in
  $B \ltimes_\beta \mathcal{G}$ the generator $(0, 1) \delta_u - (0, 1) \delta_e \in N_\beta$
  multiplied on the right by $(0, n) \delta_e$ gives $-(0, n) \delta_e \in N_\beta$ (as $u e$ is
  undefined in $\mathcal{G}$ while $e e = e$), which in turn forces $(0, n) \delta_u$,
  $(0, n) \delta_k$, $(n, 0) \delta_{k^{-1}}$, and $(n, 0) \delta_d$ into $N_\beta$, collapsing
  $T = B \ltimes_\beta^o \mathcal{G} = 0$.
  Consequently $\iota : R \to T$ is not injective ($1_R T 1_R = 0 \not\cong R$), no unital
  surjective Morita context exists between $R$ and $T$, and $R\text{-mod} \not\simeq T\text{-mod}$.
- **Disproofs & non-vacuity**:
  - Refutation of Proposition 5.1(iii):
    `Papers.arxiv_2402_16758.not_forall_embSkewOrdered_injective`.
  - Refutation of Theorem 5.2:
    `Papers.arxiv_2402_16758.not_forall_moritaEquiv_partialSkewOrderedGroupoidRing`.
  - Joint non-vacuity witness:
    `Papers.arxiv_2402_16758.nonvacuous_skewMorita_hypotheses`.
- **Downstream impact**: Theorem 5.2 depends directly on Proposition 5.1(iii) and is refuted above;
  Theorem 5.11 (`main.tex:834`) invokes the same argument for inverse semigroups and is separately
  refuted even when both skew rings are nonzero (Item 7 below).

---

### 5. Definition 5.3, Remark 5.4(3), and Theorem 5.6(ii) — Gould–Hollings Strong Premorphism Condition

- **Source statements**: Definition 5.3 (`main.tex:729`–`738`) defines an inductive groupoid
  premorphism $\psi: \mathcal{G} \to \mathcal{H}$ via Gilbert's three axioms `(i)`
  $\psi(g) * \psi(h) \le \psi(gh)$, `(ii)` $\psi(g)^{-1} = \psi(g^{-1})$, and `(iii)` $\psi$
  order-preserving (`main.tex:730`–`737`).
  Remark 5.4(3) (`main.tex:743`) then cites Gould–Hollings (2011, Definition 2.6) to state that
  every inductive groupoid premorphism satisfies $d(\psi(g \mid e)) = \psi(e) \wedge d(\psi(g))$ for
  $e \le d(g)$ and $r(\psi(e \mid g)) = \psi(e) \wedge r(\psi(g))$ for $e \le r(g)$, and Theorem
  5.6(ii) (`main.tex:765`) cites Hollings (2010, Theorem 6.1) for the isomorphism between inductive
  groupoids with premorphisms and inverse semigroups with premorphisms.
- **Note**: Remark 5.4(1)–(2) (`IsInductiveGroupoidPremorphism.pseudoproduct_eq`,
  `IsInductiveGroupoidPremorphism.dom_le`, `IsInductiveGroupoidPremorphism.ran_le`) hold under
  Gilbert's `(i)–(iii)` alone. However, Gould–Hollings (2011, Definition 2.6) and Hollings (2010,
  Definition 5.3 and Theorem 6.1) explicitly include the meet/restriction compatibility condition in
  their definition of ordered/inductive premorphisms precisely because `(i)–(iii)` alone do not
  imply Remark 5.4(3): on a finite inductive groupoid, sending all elements of $\{0 < 1\}$ into
  $\{0 < m < 1\}$ via $\psi(0) = m$ and $\psi(1) = 1$ (or collapsing meets on a finite discrete
  inductive groupoid) satisfies `(i)–(iii)` while failing $d(\psi(g \mid e)) = \psi(e) \wedge
  d(\psi(g))$.
- **Counterexample, non-vacuity & adjusted formulation**:
  - Counterexample under `(i)–(iii)` alone:
    `Papers.arxiv_2402_16758.exists_inductiveGroupoidPremorphism_not_dom_restrict_eq`.
  - Non-vacuity witness:
    `Papers.arxiv_2402_16758.nonvacuous_strongInductiveGroupoidPremorphism`.
  - Repaired predicate and theorems: `Papers.arxiv_2402_16758.IsStrongInductiveGroupoidPremorphism`,
    `Papers.arxiv_2402_16758.IsStrongInductiveGroupoidPremorphism.dom_restrict_eq`,
    `Papers.arxiv_2402_16758.IsStrongInductiveGroupoidPremorphism.ran_corestrict_eq`, and Theorem
    5.6(ii) `Papers.arxiv_2402_16758.esn_premorphism_equiv` (alongside Theorem 5.6(i)
    `Papers.arxiv_2402_16758.esn_hom_equiv`).

---

### 6. Theorem 5.10 (`main.tex:812`–`830`) — Existence Direction Refuted; Necessity and Uniqueness Proved

- **Source statement (`main.tex:812`–`814`)**: Let $\alpha$ be a preunital partial action of an
  inverse semigroup $S$ on a ring $A$. Then $\alpha$ has a globalization $\beta$ (Definition 5.8,
  `main.tex:782`–`793`) if and only if $\alpha$ is unital. Moreover, $\beta$ is unique up to
  equivalences.
- **Discrepancy in the existence direction**: Necessity (`Papers.arxiv_2402_16758.isUnital_of_isISGlobalization`)
  and uniqueness up to `ISActionEquiv` (`Papers.arxiv_2402_16758.isActionEquiv_of_isISGlobalization`)
  hold unconditionally and are proved via the ESN translation (`isISGlobalization_iff_isMinimalGlobalization`
  and `isActionEquiv_iff_poActionEquiv`). However, Definition 5.8(iv) (`main.tex:791`) requires the
  strict range-equality sum $B_s = \sum_{t t^{-1} = s s^{-1}} \beta_t(\varphi_{t^{-1} t}(A_{t^{-1} t}))$,
  so `IsISGlobalization` translates under $\mathbb{G}(S)$ directly to `IsMinimalGlobalization`, and
  the proof (`main.tex:822`) invokes the refuted existence direction of Theorem 4.7. On the
  6-element inverse subsemigroup $S = \{\emptyset, \mathrm{id}_{\{1\}}, \mathrm{id}_{\{2\}},
  \mathrm{id}_{\{2,3\}}, k = (1 \mapsto 2), k^* = (2 \mapsto 1)\} \subseteq \mathcal{I}(\{1, 2, 3\})$
  acting on $A = \mathbb{Z}$ with $A_{\mathrm{id}_{\{1\}}} = \mathbb{Z}$ and $A_s = 0$ for all other
  $s \in S$, $\alpha$ is unital, yet in any globalization $(B, \beta)$ the only $t \in S$ with
  $t t^* = \mathrm{id}_{\{2,3\}}$ is $t = \mathrm{id}_{\{2,3\}}$ ($A_t = 0$), forcing
  $B_{\mathrm{id}_{\{2,3\}}} = 0$; order monotonicity across $\mathrm{id}_{\{2\}} \preceq
  \mathrm{id}_{\{2,3\}}$ forces $B_{\mathrm{id}_{\{2\}}} = 0$, contradicting injectivity of
  $\beta_k \circ \varphi_{\mathrm{id}_{\{1\}}} : \mathbb{Z} \to B_k = B_{\mathrm{id}_{\{2\}}}$.
- **Disproof & non-vacuity**:
  - Refutation theorem:
    `Papers.arxiv_2402_16758.not_forall_exists_isISGlobalization_iff_isUnital`.
  - Joint non-vacuity witness:
    `Papers.arxiv_2402_16758.nonvacuous_isISGlobalization_hypotheses`.
- **Downstream impact**: None (Theorem 5.11 assumes $\beta$ is a given globalization of $\alpha$ and
  is separately disproved in Item 7).

---

### 7. Theorem 5.11 (`main.tex:834`–`836`) — Skew Inverse Semigroup Ring Morita Equivalence Refuted

- **Source statement (`main.tex:834`–`836`)**: Let $\alpha$ be a unital partial inverse semigroup
  action of $S$ on a ring $A$. Assume that $E(S)$ is finite. Let $\beta$ be the minimal
  globalization of $\alpha$, which is a global action of $S$ on a ring $B$. Then
  $A \ltimes_\alpha S$ and $B \ltimes_\beta S$ are Morita equivalent.
- **Note**: Even when $\alpha$ admits a genuine globalization $\beta$ (with $B_\emptyset = 0$
  and literal subset inclusions $\varphi_e : A_e \hookrightarrow B_e$) and both skew inverse
  semigroup rings are nontrivial unital rings, quotienting by the natural-order ideal
  $\mathcal{N} = \langle a \delta_s - a \delta_t : s \preceq t, a \in A_s \rangle$ (`main.tex:832`)
  need not preserve Morita equivalence. On the same 6-element inverse semigroup
  $S \subseteq \mathcal{I}(\{1, 2, 3\})$ ($|E(S)| = 4$) acting on $A = B = \mathbb{F}_2 \times
  \mathbb{F}_2$:
  - Let $\alpha$ have $A_{\mathrm{id}_{\{1\}}} = \mathbb{F}_2 \times 0$,
    $A_{\mathrm{id}_{\{2,3\}}} = 0 \times \mathbb{F}_2$, and $A_s = 0$ for
    $s \in \{\emptyset, \mathrm{id}_{\{2\}}, k, k^*\}$, with identity maps;
  - Let $\beta$ have $B_\emptyset = 0$,
    $B_{\mathrm{id}_{\{1\}}} = B_{k^*} = \mathbb{F}_2 \times 0$, and
    $B_{\mathrm{id}_{\{2\}}} = B_{\mathrm{id}_{\{2,3\}}} = B_k = 0 \times \mathbb{F}_2$, with
    $\beta_k(x, 0) = (0, x)$ and $\beta_{k^*}(0, y) = (y, 0)$.
  Then $\beta$ is a globalization of $\alpha$ in the sense of Definition 5.8 (`IsISGlobalization`),
  $A \ltimes_\alpha S \cong \mathbb{F}_2 \times \mathbb{F}_2$ (commutative, with two non-isomorphic
  2-element simple modules), whereas in $B \ltimes_\beta S$ the relation
  $(0, 1) \delta_{\mathrm{id}_{\{2\}}} \equiv (0, 1) \delta_{\mathrm{id}_{\{2,3\}}}$ identifies the
  range unit of $k$ with $(0, 1) \delta_{\mathrm{id}_{\{2,3\}}}$, giving
  $B \ltimes_\beta S \cong M_2(\mathbb{F}_2)$ (simple, whose unique minimal nonzero module has
  4 elements and endomorphism ring $\mathbb{F}_2$). Hence neither a unital surjective Morita context
  (`IdempotentMoritaEquiv`) nor any equivalence of unital torsion-free left module categories exists
  between $A \ltimes_\alpha S$ and $B \ltimes_\beta S$.
- **Disproof & non-vacuity**:
  - Refutation theorem:
    `Papers.arxiv_2402_16758.not_forall_moritaEquiv_partialSkewInverseSemigroupRing`.
  - Joint non-vacuity witness:
    `Papers.arxiv_2402_16758.nonvacuous_skewInverseSemigroupMorita_hypotheses`.
- **Downstream impact**: None (Theorem 5.11 is the concluding result of `main.tex`).

## Source & Attribution

- **Title**: *Globalization of Partial Actions of Ordered Groupoids on Rings*
- **Author(s)**: Wesley G. Lautenschlaeger, Thaísa Tamusiunas
- **Copyright**: Copyright © 2024 Wesley G. Lautenschlaeger, Thaísa Tamusiunas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16758 (`arXiv:2402.16758v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Refuted result**: Theorem 4.7 (existence direction, `main.tex:508`, `arXiv:2402.16758v1`) —
  disproved by
  `Papers.arxiv_2402_16758.not_forall_exists_isMinimalGlobalization_iff_isUnital` (non-vacuity
  witness: `Papers.arxiv_2402_16758.nonvacuous_minimalGlobalization_hypotheses`; necessity and
  uniqueness up to equivalence proved in
  `Papers.arxiv_2402_16758.isUnital_of_isMinimalGlobalization` and
  `Papers.arxiv_2402_16758.poActionEquiv_of_isMinimalGlobalization`; see `## Formalization Notes` §3).
  Downstream results depending on refuted Theorem 4.7: the universal existence direction of Theorem
  5.10 (`main.tex:812`), which is also directly disproved on inverse semigroups by
  `Papers.arxiv_2402_16758.not_forall_exists_isISGlobalization_iff_isUnital`.
- **Refuted result**: Proposition 5.1(iii) (`main.tex:691`, `arXiv:2402.16758v1`) — disproved by
  `Papers.arxiv_2402_16758.not_forall_embSkewOrdered_injective` (non-vacuity witness:
  `Papers.arxiv_2402_16758.nonvacuous_skewMorita_hypotheses`; parts (i), (ii), (iv) and corner
  surjectivity onto the homomorphic image proved in
  `Papers.arxiv_2402_16758.skewMorita_left_ideal`,
  `Papers.arxiv_2402_16758.skewMorita_right_ideal`,
  `Papers.arxiv_2402_16758.skewMorita_full_ideal`, and
  `Papers.arxiv_2402_16758.embSkewOrdered_range_eq_corner`; see `## Formalization Notes` §4). Downstream
  results depending on refuted Proposition 5.1(iii): Theorem 5.2 (`main.tex:716`, directly disproved
  by `Papers.arxiv_2402_16758.not_forall_moritaEquiv_partialSkewOrderedGroupoidRing`) and Theorem
  5.11 (`main.tex:834`, directly disproved by
  `Papers.arxiv_2402_16758.not_forall_moritaEquiv_partialSkewInverseSemigroupRing`).
- **Refuted result**: Theorem 5.2 (`main.tex:716`, `arXiv:2402.16758v1`) — disproved by
  `Papers.arxiv_2402_16758.not_forall_moritaEquiv_partialSkewOrderedGroupoidRing` (non-vacuity
  witness: `Papers.arxiv_2402_16758.nonvacuous_skewMorita_hypotheses`; general García–Simón
  equivalence proved in `Papers.arxiv_2402_16758.IdempotentMoritaContext.categoryEquiv`; see
  `## Formalization Notes` §4). Downstream results depending on refuted Theorem 5.2: Theorem 5.11
  (`main.tex:834`), which is also directly disproved on inverse semigroups by
  `Papers.arxiv_2402_16758.not_forall_moritaEquiv_partialSkewInverseSemigroupRing`.
- **Refuted result**: Theorem 5.10 (existence direction, `main.tex:812`, `arXiv:2402.16758v1`) —
  disproved by `Papers.arxiv_2402_16758.not_forall_exists_isISGlobalization_iff_isUnital`
  (non-vacuity witness: `Papers.arxiv_2402_16758.nonvacuous_isISGlobalization_hypotheses`;
  necessity and uniqueness up to equivalence proved in
  `Papers.arxiv_2402_16758.isUnital_of_isISGlobalization` and
  `Papers.arxiv_2402_16758.isActionEquiv_of_isISGlobalization`; see `## Formalization Notes` §6). Downstream
  results depending on refuted Theorem 5.10: none (Theorem 5.11 assumes $\beta$ is given as an
  explicit hypothesis and is directly disproved below).
- **Refuted result**: Theorem 5.11 (`main.tex:834`, `arXiv:2402.16758v1`) — disproved by
  `Papers.arxiv_2402_16758.not_forall_moritaEquiv_partialSkewInverseSemigroupRing` (non-vacuity
  witness: `Papers.arxiv_2402_16758.nonvacuous_skewInverseSemigroupMorita_hypotheses`; see
  `## Formalization Notes` §7). Downstream results depending on refuted Theorem 5.11: none (concluding theorem of
  `main.tex`).

## Module Layout

- `Papers/arxiv_2402_16758.lean`: Root umbrella module re-exporting all 18 leaf modules.
- `Papers/arxiv_2402_16758/Defs.lean`: Partial groupoid actions, partial ordered actions, local
  units, idempotent rings, preunital/unital/global predicates, and `POActionEquiv` (Section 2).
- `Papers/arxiv_2402_16758/Globalization.lean`: `PartialOrderedAction.IsStrong`, standard and
  general restrictions, `IsGlobalization`, and necessity of unitality (Section 3).
- `Papers/arxiv_2402_16758/CanonicalGlobalization.lean`: Function-ring carrier, ambient action,
  canonical embeddings, and equivariance/pullback lemmas for Theorem 3.6 (Section 3).
- `Papers/arxiv_2402_16758/CanonicalIdeal.lean`: Two-sided ideal property of $\varphi_e(A_e)
  \triangleleft B_e$ in the canonical globalization (Section 3).
- `Papers/arxiv_2402_16758/CanonicalExistence.lean`: Assembly of `canonicalGlobalization`, Theorem
  3.6 (`exists_globalization_iff_isUnital`), and Remark 3.7 (Section 3).
- `Papers/arxiv_2402_16758/Uniqueness.lean`: `IsMinimalGlobalization`, `pseudoproduct`, Lemmas 4.2
  and 4.4, Remark 4.3, `IsPseudoassociative`, and Remark 4.6 (Section 4).
- `Papers/arxiv_2402_16758/MinimalGlobalization.lean`: Necessity and uniqueness of minimal
  globalizations and counterexample refuting universal existence in Theorem 4.7 (Section 4).
- `Papers/arxiv_2402_16758/Examples.lean`: Examples 3.1, 3.4, 3.8, and 4.8 (Sections 3–4).
- `Papers/arxiv_2402_16758/SkewRing.lean`: `PartialSkewGroupoidRing` ($A \ltimes_\alpha \mathcal{G}$)
  and `PartialSkewOrderedGroupoidRing` ($A \ltimes_\alpha^o \mathcal{G}$) (Section 2, Subsection 5.1).
- `Papers/arxiv_2402_16758/SkewEmbedding.lean`: `embSkew`, `embSkewOrdered`, `embeddedOneR`, and
  Proposition 5.1(i), (ii), (iv) plus $1_R T 1_R = \iota(R)$ (Subsection 5.1).
- `Papers/arxiv_2402_16758/SkewMorita.lean`: Counterexamples refuting Proposition 5.1(iii) and
  Theorem 5.2 (Subsection 5.1).
- `Papers/arxiv_2402_16758/MoritaContext.lean`: `NonUnitalModule`, `UnitalTorsionFreeMod`,
  `IdempotentMoritaContext`, and `IdempotentMoritaEquiv` (Subsection 5.1).
- `Papers/arxiv_2402_16758/MoritaEquivalence.lean`: García–Simón equivalence of categories
  `IdempotentMoritaContext.categoryEquiv` (Subsection 5.1).
- `Papers/arxiv_2402_16758/InverseSemigroupPremorphism.lean`: `IsInductiveGroupoidPremorphism`,
  `IsStrongInductiveGroupoidPremorphism`, `IsInverseSemigroupPremorphism`, Remark 5.4, and Theorem
  5.6 (`esn_hom_equiv`, `esn_premorphism_equiv`) (Subsection 5.2).
- `Papers/arxiv_2402_16758/InverseSemigroupAction.lean`: `PartialInverseSemigroupAction`,
  `ISActionEquiv`, `IsISGlobalization`, and Lemma 5.9 (`inducedPremorphism`) (Subsection 5.2).
- `Papers/arxiv_2402_16758/InverseSemigroupESN.lean`: Bidirectional ESN translation between partial
  actions of $S$ and strong meet-preserving partial ordered actions of $\mathbb{G}(S)$, plus local
  units of inverse semigroup globalizations (Subsection 5.2).
- `Papers/arxiv_2402_16758/InverseSemigroupSkewRing.lean`: `PartialSkewInverseSemigroupRingPre`,
  `skewInverseOrderIdeal`, and `PartialSkewInverseSemigroupRing` ($A \ltimes_\alpha S$)
  (Subsection 5.2).
- `Papers/arxiv_2402_16758/InverseSemigroupGlobalization.lean`: Sound necessity and uniqueness parts
  of Theorem 5.10 and counterexamples refuting Theorem 5.10 (existence) and Theorem 5.11
  (Subsection 5.2).

## Source-to-Lean Correspondence

| Compiled item (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Ordered & inductive groupoids (`main.tex:89`–`100`) | `CategoryTheory.PartialGroupoid.IsOrderedGroupoid`, `CategoryTheory.PartialGroupoid.IsInductiveGroupoid` | Imported from `PaperLib.CategoryTheory.Groupoid.InductiveGroupoid`. |
| Definition 2.1 (`main.tex:102`–`116`) | `Papers.arxiv_2402_16758.PartialGroupoidAction`, `Papers.arxiv_2402_16758.PartialOrderedAction` | Partial groupoid actions `(P1)–(P3)` and P.O. actions `(PO)`. |
| Bagio–Paques Lemma 1.1 (`main.tex:125`–`129`) | `Papers.arxiv_2402_16758.PartialGroupoidAction.actVal_inv_actVal`, `Papers.arxiv_2402_16758.PartialGroupoidAction.actVal_actVal_inv`, `Papers.arxiv_2402_16758.PartialGroupoidAction.mem_inf_mul_iff` | Inverse and domain-intersection identities. |
| Unital, preunital, local units, equivalence, global (`main.tex:131`–`142`) | `Papers.arxiv_2402_16758.PartialGroupoidAction.IsUnital`, `Papers.arxiv_2402_16758.PartialGroupoidAction.IsPreunital`, `Papers.arxiv_2402_16758.PartialGroupoidAction.HasLocalUnits`, `Papers.arxiv_2402_16758.PartialGroupoidAction.hasLocalUnits_of_isPreunital`, `Papers.arxiv_2402_16758.POActionEquiv`, `Papers.arxiv_2402_16758.PartialGroupoidAction.IsGlobal` | Equivalence with central-idempotent generation in `PartialGroupoidAction.isUnital_iff_centralIdempotentGen`. |
| Partial skew groupoid ring $A \ltimes_\alpha \mathcal{G}$ (`main.tex:144`–`152`) | `Papers.arxiv_2402_16758.PartialSkewGroupoidRing`, `Papers.arxiv_2402_16758.PartialSkewGroupoidRing.nonUnitalRingOfIsUnital`, `Papers.arxiv_2402_16758.PartialSkewGroupoidRing.ringOfIsUnitalFinite` | Associativity under unitality or globality; identity $\sum_{e \in \mathcal{G}_0} 1_e \delta_e$ when $\mathcal{G}_0$ is finite. |
| Definition 2.3 (`main.tex:154`–`156`) | `Papers.arxiv_2402_16758.skewOrderIdeal`, `Papers.arxiv_2402_16758.PartialSkewOrderedGroupoidRing`, `Papers.arxiv_2402_16758.PartialSkewOrderedGroupoidRingOfIsGlobal` | Quotient $A \ltimes_\alpha^o \mathcal{G} = (A \ltimes_\alpha \mathcal{G}) / N$. |
| Standard & general restrictions (`main.tex:160`–`167`, `199`–`200`) | `Papers.arxiv_2402_16758.standardRestriction`, `Papers.arxiv_2402_16758.generalRestriction` | Verified as `PartialOrderedAction`s. |
| Example 3.1 (`main.tex:169`–`179`) | `Papers.arxiv_2402_16758.ex1GlobalAction`, `Papers.arxiv_2402_16758.ex1RestrictedAction`, `Papers.arxiv_2402_16758.ex1Restricted_equiv_standardRestriction` | Five-element inductive groupoid acting on $R e_1 \oplus R e_2 \oplus R e_3$. |
| Remark 3.2 (`main.tex:181`–`193`) | `Papers.arxiv_2402_16758.isStrong_standardRestriction` | Standard restrictions satisfy $A_{(e \mid g)} = A_e \cap A_g$. |
| Definition 3.3 (`main.tex:195`–`197`) | `Papers.arxiv_2402_16758.PartialOrderedAction.IsStrong` | Strong partial ordered actions. |
| Example 3.4 (`main.tex:203`–`217`) | `Papers.arxiv_2402_16758.ex2Action`, `Papers.arxiv_2402_16758.ex2Action_isUnital`, `Papers.arxiv_2402_16758.ex2Action_admits_globalization`, `Papers.arxiv_2402_16758.ex2Action_not_isStrong` | Unital P.O. action admitting a globalization that is not strong (hence not a standard restriction). |
| Definition 3.5 (`main.tex:224`–`235`) | `Papers.arxiv_2402_16758.IsGlobalization` | Bundled ordered globalization data satisfying `(i)–(iv)`. |
| Theorem 3.6 (`main.tex:241`–`376`) | `Papers.arxiv_2402_16758.exists_globalization_iff_isUnital`, `Papers.arxiv_2402_16758.isUnital_of_isGlobalization`, `Papers.arxiv_2402_16758.isGlobalization_canonicalGlobalization` | Preunital $\alpha$ admits an ordered globalization iff $\alpha$ is unital. |
| Remark 3.7 (`main.tex:378`–`384`) | `Papers.arxiv_2402_16758.exists_nonUnital_canonicalGlobalization`, `Papers.arxiv_2402_16758.hasLocalUnits_canonicalGlobalization`, `Papers.arxiv_2402_16758.isIdempotentRing_canonicalGlobalization` | Non-unitality witness for $B$, local units, and idempotency $B^2 = B$. |
| Example 3.8 (`main.tex:386`–`410`) | `Papers.arxiv_2402_16758.ex1IsGlobalization_original`, `Papers.arxiv_2402_16758.ex1_not_poActionEquiv_canonical_of_isDomain` | Non-uniqueness of non-minimal globalizations over `[CommRing R] [IsDomain R]` (`## Formalization Notes` §1). |
| Definition 4.1 (`main.tex:416`–`422`) | `Papers.arxiv_2402_16758.IsMinimalGlobalization` | Minimal globalization condition `(iv')` $B_g = \sum_{r(h) = r(g)} \beta_h(\varphi_{d(h)}(A_{d(h)}))$. |
| Lemma 4.2 (`main.tex:434`–`476`) | `Papers.arxiv_2402_16758.isPseudomultiplicative_iff_isStrong_and_preservesIdemInf`, `Papers.arxiv_2402_16758.isStrong_of_isPseudomultiplicative`, `Papers.arxiv_2402_16758.exists_isStrong_not_isPseudomultiplicative_and_not_preservesIdemInf` | Repaired with `PreservesIdemInf` ($A_{e \wedge f} = A_e \cap A_f$) and paired with counterexample (`## Formalization Notes` §2). |
| Remark 4.3 (`main.tex:478`–`480`) | `Papers.arxiv_2402_16758.mem_inf_pseudoproduct_iff` | Domain-intersection identity for pseudoproducts under `(PS)`. |
| Lemma 4.4 (`main.tex:484`–`496`) | `Papers.arxiv_2402_16758.PartialOrderedAction.carrier_restrict_eq_inf`, `Papers.arxiv_2402_16758.PartialOrderedAction.carrier_idemInf_eq_inf`, `Papers.arxiv_2402_16758.exists_isStrong_not_isPseudomultiplicative_and_not_preservesIdemInf` | Part (i) direct from `IsStrong`; part (ii) repaired with `PreservesIdemInf` (`## Formalization Notes` §2). |
| Definition 4.5 (`main.tex:498`–`500`) | `Papers.arxiv_2402_16758.IsPseudoassociative` | Pseudoassociative ordered groupoids. |
| Remark 4.6 (`main.tex:502`–`504`) | `Papers.arxiv_2402_16758.IsOrderedGroupoid.pseudoproduct_assoc`, `Papers.arxiv_2402_16758.IsInductiveGroupoid.isPseudoassociative` | Lawson Lemma 4.1.6 and pseudoassociativity of inductive groupoids. |
| Theorem 4.7 (`main.tex:508`–`666`) | `Papers.arxiv_2402_16758.isUnital_of_isMinimalGlobalization`, `Papers.arxiv_2402_16758.poActionEquiv_of_isMinimalGlobalization`, `Papers.arxiv_2402_16758.not_forall_exists_isMinimalGlobalization_iff_isUnital`, `Papers.arxiv_2402_16758.nonvacuous_minimalGlobalization_hypotheses` | Necessity and uniqueness proved; universal existence refuted (`## Formalization Notes` §3). |
| Example 4.8 (`main.tex:668`–`674`) | `Papers.arxiv_2402_16758.ex1FuncMinimalGlobalization`, `Papers.arxiv_2402_16758.ex1IsMinimalGlobalization_func`, `Papers.arxiv_2402_16758.ex1FuncMinimalGlobalization_equiv` | Explicit minimal globalization on Example 3.1 equivalent to $\beta$. |
| Proposition 5.1 (`main.tex:684`–`702`) | `Papers.arxiv_2402_16758.skewMorita_left_ideal`, `Papers.arxiv_2402_16758.skewMorita_right_ideal`, `Papers.arxiv_2402_16758.embSkewOrdered_range_eq_corner`, `Papers.arxiv_2402_16758.skewMorita_full_ideal`, `Papers.arxiv_2402_16758.not_forall_embSkewOrdered_injective`, `Papers.arxiv_2402_16758.nonvacuous_skewMorita_hypotheses` | Parts (i), (ii), (iv) and $1_R T 1_R = \iota(R)$ proved; injectivity in part (iii) refuted (`## Formalization Notes` §4). |
| García–Simón Morita theory (`main.tex:704`–`714`) | `Papers.arxiv_2402_16758.UnitalTorsionFreeMod`, `Papers.arxiv_2402_16758.IdempotentMoritaContext`, `Papers.arxiv_2402_16758.IdempotentMoritaEquiv`, `Papers.arxiv_2402_16758.IdempotentMoritaContext.categoryEquiv` | Equivalence $R\text{-mod} \simeq R'\text{-mod}$ for unital surjective Morita contexts. |
| Theorem 5.2 (`main.tex:716`–`723`) | `Papers.arxiv_2402_16758.not_forall_moritaEquiv_partialSkewOrderedGroupoidRing`, `Papers.arxiv_2402_16758.nonvacuous_skewMorita_hypotheses` | Refuted on finite inductive groupoids (`## Formalization Notes` §4). |
| Definition 5.3 (`main.tex:729`–`738`) | `Papers.arxiv_2402_16758.IsInductiveGroupoidPremorphism`, `Papers.arxiv_2402_16758.IsStrongInductiveGroupoidPremorphism` | Inductive groupoid premorphisms and Gould–Hollings strong premorphism predicate (`## Formalization Notes` §5). |
| Remark 5.4 (`main.tex:740`–`744`) | `Papers.arxiv_2402_16758.IsInductiveGroupoidPremorphism.pseudoproduct_eq`, `Papers.arxiv_2402_16758.IsInductiveGroupoidPremorphism.dom_le`, `Papers.arxiv_2402_16758.IsStrongInductiveGroupoidPremorphism.dom_restrict_eq`, `Papers.arxiv_2402_16758.exists_inductiveGroupoidPremorphism_not_dom_restrict_eq` | Parts (1)–(2) under Gilbert's `(i)–(iii)`; part (3) repaired with `IsStrongInductiveGroupoidPremorphism` (`## Formalization Notes` §5). |
| Definition 5.5 (`main.tex:748`–`757`) | `Papers.arxiv_2402_16758.IsInverseSemigroupPremorphism` | Inverse semigroup premorphisms. |
| Theorem 5.6 (`main.tex:761`–`767`) | `Papers.arxiv_2402_16758.esn_hom_equiv`, `Papers.arxiv_2402_16758.esn_premorphism_equiv` | ESN equivalences; part (ii) proved under `IsStrongInductiveGroupoidPremorphism` (`## Formalization Notes` §5). |
| Definition 5.7 (`main.tex:771`–`779`) | `Papers.arxiv_2402_16758.PartialInverseSemigroupAction` | Partial inverse semigroup actions `(P1')–(P3')`. |
| Definition 5.8 (`main.tex:782`–`793`) | `Papers.arxiv_2402_16758.PartialInverseSemigroupAction.IsISGlobalization` | Globalizations of partial inverse semigroup actions. |
| Lemma 5.9 (`main.tex:803`–`808`) | `Papers.arxiv_2402_16758.PartialInverseSemigroupAction.inducedPremorphism`, `Papers.arxiv_2402_16758.PartialInverseSemigroupAction.isInverseSemigroupPremorphism_inducedPremorphism` | Induced premorphism $\gamma_\alpha : S \to \mathcal{I}(A)$. |
| Theorem 5.10 (`main.tex:812`–`830`) | `Papers.arxiv_2402_16758.isISGlobalization_iff_isMinimalGlobalization`, `Papers.arxiv_2402_16758.isUnital_of_isISGlobalization`, `Papers.arxiv_2402_16758.isActionEquiv_of_isISGlobalization`, `Papers.arxiv_2402_16758.not_forall_exists_isISGlobalization_iff_isUnital`, `Papers.arxiv_2402_16758.nonvacuous_isISGlobalization_hypotheses` | Necessity and uniqueness proved via ESN translation; universal existence refuted (`## Formalization Notes` §6). |
| Partial skew inverse semigroup ring $A \ltimes_\alpha S$ (`main.tex:831`–`833`) | `Papers.arxiv_2402_16758.PartialSkewInverseSemigroupRing` | Associative quotient ring $A \ltimes_\alpha S = \mathcal{L}/\mathcal{N}$ constructed. |
| Theorem 5.11 (`main.tex:834`–`836`) | `Papers.arxiv_2402_16758.not_forall_moritaEquiv_partialSkewInverseSemigroupRing`, `Papers.arxiv_2402_16758.nonvacuous_skewInverseSemigroupMorita_hypotheses` | Universal Morita equivalence refuted (`## Formalization Notes` §7). |
