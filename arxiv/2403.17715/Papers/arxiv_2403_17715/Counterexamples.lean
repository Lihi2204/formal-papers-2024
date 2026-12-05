module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarula Chang, Jianxi Li, Yirong Zheng, "A
   characterization on trees $T$ with $m(T, \lambda)=p(T)-2$", arXiv:2403.17715,
   https://arxiv.org/abs/2403.17715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17715.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Counterexamples and Non-Vacuity Witnesses for `arXiv:2403.17715v1`

This module formalizes concrete counterexamples to the three refuted claims in `arXiv:2403.17715v1`
(`p-2-0325.tex`), together with non-vacuity witnesses showing that
the standing hypotheses of each claim are jointly satisfiable on genuine tree carriers:

1. **Theorem 1.4 (`\label{1.40}`, `p-2-0325.tex:202-207`)**: The star $T = K_{1,3}$
   (`balancedTree 1 ![3]`) on $4$ vertices is a tree with $p(T) = 3$ and adjacency eigenvalue
   $\lambda = \sqrt{3}$ of multiplicity $m(T, \sqrt{3}) = 1 = p(T) - 2$, but
   $T \notin \Gamma^2_1(\sqrt{3})$ (`not_inGammaTwo_one_sqrt_three_balancedTree_one_three`,
   `not_theorem1_4_only_if`, `not_theorem1_4`).
2. **Theorem 1.5 (`\label{1.4}`, `p-2-0325.tex:209-215`)**: The double star
   $T_6 = \mathrm{bridgeJoin}\ (\mathrm{pathGraph}\ 3)\ (\mathrm{pathGraph}\ 3)\ 1\ 1$ on $6$
   vertices is a tree with $p(T_6) = 4 \ge 4$, $\gamma(T_6) = 2$, and adjacency eigenvalue
   $\lambda = 0$ of multiplicity $m(T_6, 0) = 2 = p(T_6) - 2$, but
   $T_6 \notin \Gamma^2_{\gamma(T_6)}(0)$ (`not_inGammaTwo_two_zero_doubleStarSix`,
   `not_theorem1_5_only_if`, `not_theorem1_5`).
3. **Claim 3 (`p-2-0325.tex:571-572`)**: The $8$-vertex tree
   $T_8 = \mathrm{bridgeJoin}\ (\mathrm{pathGraph}\ 3)\ (\mathrm{pathGraph}\ 5)\ 1\ 2$ is a tree
   with $p(T_8) = 4 \ge 4$ and adjacency eigenvalue $\lambda = 0$ of multiplicity
   $m(T_8, 0) = 2 = p(T_8) - 2$. At the peripheral major vertex $w = \mathrm{inr}\ 2$ of degree
   $s = 3$, every connected component of $T_8 - w$ is a path ($P_2, P_2, P_3$), and two distinct
   components $C_1, C_2 \simeq P_2$ both satisfy $m(C_i, 0) = 0 = p(C_i) - 2 \neq p(C_i) - 1$,
   refuting Claim 3 (`not_claim3`).
4. **Theorem 1.5 literal "If" direction (`\label{1.4}`, `p-2-0325.tex:209-215`)**: The $9$-vertex
   tree $T_9 = \mathrm{bridgeJoin}\ K_{1,3}\ P_5\ \mathrm{k13Leaf0}\ 2$ has $p(T_9) = 4 \ge 4$,
   $\gamma(T_9) = 2$, $\lambda = 1$ as an eigenvalue ($m(T_9, 1) = 1$), and $T_9 \in \Gamma^2_2(1)$
   via $K_{1,3} \in \Gamma^2_1(1)$, yet $m(T_9, 1) = 1 \neq 2 = p(T_9) - 2$, refuting the
   literal "If" direction on unmodified `InGammaTwo` (`not_theorem1_5_if`).
-/

public section

namespace Papers.arxiv_2403_17715

open SimpleGraph
open scoped Matrix Polynomial Papers.arxiv_2403_17715

/-! ### 1. General Spectral and Component Helpers -/

private lemma eigenvalueMultiplicity_eq_of_charpoly_eq_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (k : ℕ) (q : ℝ[X])
    (hchar : (G.adjMatrix ℝ).charpoly = (Polynomial.X - Polynomial.C lam) ^ k * q)
    (hq : q.eval lam ≠ 0) :
    G.eigenvalueMultiplicity lam = k := by
  have hmonic : ((G.adjMatrix ℝ).charpoly).Monic := Matrix.charpoly_monic _
  have hne : (G.adjMatrix ℝ).charpoly ≠ 0 := hmonic.ne_zero
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hchar
    exact hne hchar
  have hpow_ne : (Polynomial.X - Polynomial.C lam) ^ k ≠ 0 :=
    pow_ne_zero k (Polynomial.X_sub_C_ne_zero lam)
  rw [eigenvalueMultiplicity_def, spectrumMultiset_def, Polynomial.count_roots, hchar,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hpow_ne hq_ne),
    Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero (Polynomial.IsRoot.def.not.mpr hq), add_zero]

private lemma charpoly_adjMatrix_eq_X_pow_of_no_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno : ∀ u v : V, ¬ G.Adj u v) :
    (G.adjMatrix ℝ).charpoly = Polynomial.X ^ Fintype.card V := by
  have hadj : G.adjMatrix ℝ = 0 := by
    ext u v
    simp [adjMatrix_apply, hno u v]
  rw [hadj, Matrix.charpoly_zero]

private lemma card_connectedComponent_eq_one_of_no_adj {V : Type*}
    (G : SimpleGraph V) (hno : ∀ u v : V, ¬ G.Adj u v) (C : G.ConnectedComponent)
    [Fintype C] :
    Fintype.card C = 1 := by
  rcases C.exists_rep with ⟨v, rfl⟩
  refine Fintype.card_eq_one_iff.mpr ⟨⟨v, rfl⟩, ?_⟩
  rintro ⟨y, hy⟩
  ext
  have hreach : G.Reachable y v := ConnectedComponent.exact hy
  obtain ⟨w⟩ := hreach
  cases w with
  | nil => rfl
  | @cons _ _ _ hab _ => exact False.elim (hno _ _ hab)

private def bridgeJoinAdjProp {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) (x y : V ⊕ W) : Prop :=
  match x, y with
  | .inl u, .inl v => G.Adj u v
  | .inr w, .inr z => H.Adj w z
  | .inl u, .inr w => u = a ∧ w = b
  | .inr w, .inl u => u = a ∧ w = b

private instance instDecidableRelBridgeJoinAdjProp {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (a : V) (b : W) :
    DecidableRel (bridgeJoinAdjProp G H a b) :=
  fun x y ↦ match x, y with
    | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
    | .inr w, .inr z => inferInstanceAs (Decidable (H.Adj w z))
    | .inl u, .inr w => inferInstanceAs (Decidable (u = a ∧ w = b))
    | .inr w, .inl u => inferInstanceAs (Decidable (u = a ∧ w = b))

private lemma bridgeJoin_adj_iff {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) (x y : V ⊕ W) :
    (bridgeJoin G H a b).Adj x y ↔ bridgeJoinAdjProp G H a b x y := by
  rcases x with u | w <;> rcases y with v | z <;> simp [bridgeJoinAdjProp]

private lemma degree_bridgeJoin_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (a : V) (b : W) (x : V ⊕ W) :
    (bridgeJoin G H a b).degree x =
      match x with
      | .inl u => if u = a then G.degree u + 1 else G.degree u
      | .inr w => if w = b then H.degree w + 1 else H.degree w := by
  rcases x with u | w
  · exact G.degree_bridgeJoin_inl H a b u
  · exact G.degree_bridgeJoin_inr H a b w

private lemma degree_deleteVertex_bridgeJoin_eq_card_filter {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (a : V) (b : W) (u : V ⊕ W)
    (y : {v : V ⊕ W // v ≠ u}) :
    (deleteVertex (bridgeJoin G H a b) u).degree y =
      (Finset.univ.filter fun z : {v : V ⊕ W // v ≠ u} ↦
        bridgeJoinAdjProp G H a b y.1 z.1).card := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  congr 1
  ext z
  simp [bridgeJoin_adj_iff]

private lemma natCard_neighborSet_component_le_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent) (u : C) :
    Nat.card (C.toSimpleGraph.neighborSet u) ≤ G.degree u.1 := by
  rw [← G.card_neighborSet_eq_degree u.1, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective
    (fun v : C.toSimpleGraph.neighborSet u ↦ (⟨v.1.1, v.2⟩ : G.neighborSet u.1)) ?_
  intro a b hab
  ext
  exact congrArg (fun z : G.neighborSet u.1 ↦ z.1) hab

private lemma exists_three_le_degree_of_majorCount_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    (hmaj : majorCount C.toSimpleGraph = 1) :
    ∃ x : V, 3 ≤ G.degree x := by
  rw [majorCount_def] at hmaj
  have hpos : 0 < Nat.card {u : C // 3 ≤ Nat.card (C.toSimpleGraph.neighborSet u)} := by omega
  obtain ⟨⟨u, hu⟩⟩ := Nat.card_pos_iff.mp hpos
  exact ⟨u.1, hu.trans (natCard_neighborSet_component_le_degree G C u)⟩

private lemma walk_imp {V : Type*} (H : SimpleGraph V) (P : V → Prop)
    (hclosed : ∀ x y : V, P x → H.Adj x y → P y)
    {a x : V} (w : H.Walk a x) (ha : P a) : P x := by
  induction w with
  | nil => exact ha
  | @cons u v _ huv _ ih => exact ih (hclosed u v ha huv)

private lemma mem_connectedComponentMk_imp {V : Type*} (H : SimpleGraph V) (a : V)
    (P : V → Prop) (ha : P a) (hclosed : ∀ x y : V, P x → H.Adj x y → P y)
    {x : V} (hx : x ∈ (H.connectedComponentMk a : Set V)) : P x := by
  obtain ⟨w⟩ : H.Reachable a x := ConnectedComponent.exact hx.symm
  exact walk_imp H P hclosed w ha

private def connectedComponentIsoPathGraphTwo {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    (a b : V) (hab : H.Adj a b)
    (hclosed : ∀ x y : V, (x = a ∨ x = b) → H.Adj x y → (y = a ∨ y = b)) :
    (H.connectedComponentMk a).toSimpleGraph ≃g pathGraph 2 := by
  let C := H.connectedComponentMk a
  have hne : a ≠ b := hab.ne
  have ha : a ∈ (C : Set V) := rfl
  have hb : b ∈ (C : Set V) := ConnectedComponent.eq.mpr hab.symm.reachable
  have hmem : ∀ u : C, u.1 = a ∨ u.1 = b := fun u ↦
    mem_connectedComponentMk_imp H a (fun x ↦ x = a ∨ x = b) (Or.inl rfl) hclosed u.2
  refine
    { toFun := fun u ↦ if u.1 = a then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨a, ha⟩ else ⟨b, hb⟩
      left_inv := fun u ↦ by
        rcases hmem u with h | h <;> (ext; simp [h, hne.symm])
      right_inv := fun i ↦ by
        fin_cases i <;> simp [hne.symm]
      map_rel_iff' := @fun u v ↦ by
        change (pathGraph 2).Adj (if u.1 = a then 0 else 1) (if v.1 = a then 0 else 1) ↔
          H.Adj u.1 v.1
        rcases hmem u with hu | hu <;> rcases hmem v with hv | hv <;>
          simp [hu, hv, hne.symm, hab, hab.symm, pathGraph_adj] }

private def connectedComponentIsoPathGraphThree {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    (a b c : V) (hab : H.Adj a b) (hbc : H.Adj b c) (hac : ¬ H.Adj a c) (hne_ac : a ≠ c)
    (hclosed : ∀ x y : V, (x = a ∨ x = b ∨ x = c) → H.Adj x y → (y = a ∨ y = b ∨ y = c)) :
    (H.connectedComponentMk a).toSimpleGraph ≃g pathGraph 3 := by
  let C := H.connectedComponentMk a
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hca : ¬ H.Adj c a := fun h ↦ hac h.symm
  have ha : a ∈ (C : Set V) := rfl
  have hb : b ∈ (C : Set V) := ConnectedComponent.eq.mpr hab.symm.reachable
  have hc : c ∈ (C : Set V) :=
    ConnectedComponent.eq.mpr (hbc.symm.reachable.trans hab.symm.reachable)
  have hmem : ∀ u : C, u.1 = a ∨ u.1 = b ∨ u.1 = c := fun u ↦
    mem_connectedComponentMk_imp H a (fun x ↦ x = a ∨ x = b ∨ x = c) (Or.inl rfl) hclosed u.2
  refine
    { toFun := fun u ↦ if u.1 = a then 0 else if u.1 = b then 1 else 2
      invFun := fun i ↦ if i = 0 then ⟨a, ha⟩ else if i = 1 then ⟨b, hb⟩ else ⟨c, hc⟩
      left_inv := fun u ↦ by
        rcases hmem u with h | h | h <;>
          (ext; simp [h, hne_ab.symm, hne_ac.symm, hne_bc.symm])
      right_inv := fun i ↦ by
        fin_cases i <;> simp [hne_ab.symm, hne_ac.symm, hne_bc.symm]
      map_rel_iff' := @fun u v ↦ by
        change (pathGraph 3).Adj (if u.1 = a then 0 else if u.1 = b then 1 else 2)
          (if v.1 = a then 0 else if v.1 = b then 1 else 2) ↔ H.Adj u.1 v.1
        rcases hmem u with hu | hu | hu <;> rcases hmem v with hv | hv | hv <;>
          simp [hu, hv, hne_ab.symm, hne_ac.symm, hne_bc.symm, hab, hab.symm, hbc, hbc.symm,
            hac, hca, pathGraph_adj] }

/-! ### 2. Refutation of Theorem 1.4 ($K_{1,3}$ at $\lambda = \sqrt{3}$) -/

/-- The star $K_{1,3}$ (`balancedTree 1 ![3]`) has pendant count $p(K_{1,3}) = 3$. -/
theorem pendantCount_balancedTree_one_three :
    pendantCount (balancedTree 1 ![3]) = 3 := by
  rw [pendantCount_eq_ite_card_filter]
  decide

/-- The star $K_{1,3}$ (`balancedTree 1 ![3]`) has major vertex count $\gamma(K_{1,3}) = 1$. -/
theorem majorCount_balancedTree_one_three :
    majorCount (balancedTree 1 ![3]) = 1 := by
  rw [majorCount_eq_card_filter]
  decide

/-- The eigenvalue $\lambda = \sqrt{3}$ of $K_{1,3}$ (`balancedTree 1 ![3]`) has multiplicity
$m(K_{1,3}, \sqrt{3}) = 1$. -/
theorem eigenvalueMultiplicity_balancedTree_one_three_sqrt_three :
    (balancedTree 1 ![3]).eigenvalueMultiplicity (Real.sqrt 3) = 1 := by
  refine eigenvalueMultiplicity_eq_of_charpoly_eq_mul (balancedTree 1 ![3]) (Real.sqrt 3) 1
    ((Polynomial.X + Polynomial.C (Real.sqrt 3)) * Polynomial.X ^ 2) ?_ ?_
  · rw [charpoly_adjMatrix_balancedTree_one_three]
    have hsq : Polynomial.C (Real.sqrt 3) * Polynomial.C (Real.sqrt 3) = (3 : ℝ[X]) := by
      rw [← Polynomial.C_mul, Real.mul_self_sqrt (by norm_num)]
      rfl
    linear_combination hsq * Polynomial.X ^ 2
  · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow]
    positivity

/-- $\lambda = \sqrt{3}$ is an adjacency eigenvalue of $K_{1,3}$ (`balancedTree 1 ![3]`). -/
theorem isEigenvalue_balancedTree_one_three_sqrt_three :
    IsEigenvalue (balancedTree 1 ![3]) (Real.sqrt 3) := by
  rw [isEigenvalue_iff_pos_eigenvalueMultiplicity,
    eigenvalueMultiplicity_balancedTree_one_three_sqrt_three]
  exact Nat.zero_lt_one

/-- The coprime cosine parameters of $\lambda = \sqrt{3} = 2\cos(\pi/6)$ are $(i, m) = (1, 5)$. -/
theorem isCosineParam_one_five_sqrt_three :
    IsCosineParam 1 5 (Real.sqrt 3) := by
  rw [isCosineParam_def]
  refine ⟨le_rfl, by norm_num, by decide, ?_⟩
  push_cast
  have harg : (1 : ℝ) * Real.pi / (5 + 1) = Real.pi / 6 := by ring
  rw [harg, Real.cos_pi_div_six]
  ring

private lemma not_inGammaTwoZero_sqrt_three_of_card_eq_one {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hcard : Fintype.card W = 1) :
    ¬ InGammaTwoZero (Real.sqrt 3) H := by
  rw [inGammaTwoZero_def]
  rintro ⟨_, n, v, hgz, _, ⟨e⟩⟩
  rw [inGammaZero_def] at hgz
  have hcard_del : Fintype.card {x : Fin n // x ≠ v} = 1 := by
    rw [← Fintype.card_congr e.toEquiv, hcard]
  have hn : n = 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique] at hcard_del
    have hv := v.isLt
    omega
  subst hn
  rcases hgz with ⟨i, m, n', hcos, _, hmod, ⟨ep⟩⟩
  have hn' : n' = 2 := by
    have hc := Fintype.card_congr ep.toEquiv
    simpa using hc.symm
  obtain ⟨_, rfl⟩ := isCosineParam_unique hcos isCosineParam_one_five_sqrt_three
  omega

/-- The star $K_{1,3}$ (`balancedTree 1 ![3]`) does not belong to $\Gamma^2_1(\sqrt{3})$. -/
theorem not_inGammaTwo_one_sqrt_three_balancedTree_one_three :
    ¬ InGammaTwo 1 (Real.sqrt 3) (balancedTree 1 ![3]) := by
  classical
  intro h
  rcases (inGammaTwo_one_iff (Real.sqrt 3) (balancedTree 1 ![3])).mp h with
    ⟨_, _, w, hw, _, hcases⟩
  rw [isMajorVertex_iff] at hw
  have hall : ∀ u : BalancedTreeVertex 1 ![3],
      3 ≤ (balancedTree 1 ![3]).degree u → u = balancedTreeRoot 1 ![3] := by
    decide
  obtain rfl : w = balancedTreeRoot 1 ![3] := hall w hw
  have hno : ∀ x y : {v : BalancedTreeVertex 1 ![3] // v ≠ balancedTreeRoot 1 ![3]},
      ¬ (deleteVertex (balancedTree 1 ![3]) (balancedTreeRoot 1 ![3])).Adj x y := by
    simp only [deleteVertex_adj]
    decide
  obtain ⟨C₁, hC₁⟩ :
      ∃ C₁ : (deleteVertex (balancedTree 1 ![3]) (balancedTreeRoot 1 ![3])).ConnectedComponent,
        InGammaTwoZero (Real.sqrt 3) C₁.toSimpleGraph := by
    rcases hcases with ⟨_, hallC⟩ | ⟨C₁, hC₁, _⟩
    · let u₀ : {v : BalancedTreeVertex 1 ![3] // v ≠ balancedTreeRoot 1 ![3]} :=
        ⟨⟨1, ⟨0, by decide⟩⟩, by decide⟩
      exact ⟨(deleteVertex _ _).connectedComponentMk u₀, hallC _⟩
    · exact ⟨C₁, hC₁⟩
  have hcard : Fintype.card C₁ = 1 :=
    card_connectedComponent_eq_one_of_no_adj _ hno C₁
  exact not_inGammaTwoZero_sqrt_three_of_card_eq_one C₁.toSimpleGraph hcard hC₁

/-- The standing hypotheses of Theorem 1.4 (`p-2-0325.tex:202-207`) are jointly non-vacuous on
$K_{1,3}$ (`balancedTree 1 ![3]`) at $\lambda = \sqrt{3}$. -/
theorem theorem1_4_standing_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (T : SimpleGraph V) (_ : DecidableRel T.Adj) (lam : ℝ),
      T.IsTree ∧ pendantCount T = 3 ∧ IsEigenvalue T lam ∧
        T.eigenvalueMultiplicity lam = pendantCount T - 2 :=
  ⟨BalancedTreeVertex 1 ![3], inferInstance, inferInstance, balancedTree 1 ![3], inferInstance,
    Real.sqrt 3, balancedTree_isTree 1 ![3], pendantCount_balancedTree_one_three,
    isEigenvalue_balancedTree_one_three_sqrt_three, by
      rw [eigenvalueMultiplicity_balancedTree_one_three_sqrt_three,
        pendantCount_balancedTree_one_three]⟩

/-- Counterexample to the necessity (`only if`) direction of Theorem 1.4 (`\label{1.40}`,
`p-2-0325.tex:202-207`): there exists a tree $T$ with $p(T) = 3$ and eigenvalue $\lambda$ satisfying
$m(T, \lambda) = p(T) - 2$, yet $T \notin \Gamma^2_1(\lambda)$. -/
theorem not_theorem1_4_only_if :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (T : SimpleGraph V) (_ : DecidableRel T.Adj) (lam : ℝ),
      T.IsTree ∧ pendantCount T = 3 ∧ IsEigenvalue T lam ∧
        T.eigenvalueMultiplicity lam = pendantCount T - 2 ∧ ¬ InGammaTwo 1 lam T :=
  ⟨BalancedTreeVertex 1 ![3], inferInstance, inferInstance, balancedTree 1 ![3], inferInstance,
    Real.sqrt 3, balancedTree_isTree 1 ![3], pendantCount_balancedTree_one_three,
    isEigenvalue_balancedTree_one_three_sqrt_three, by
      rw [eigenvalueMultiplicity_balancedTree_one_three_sqrt_three,
        pendantCount_balancedTree_one_three],
    not_inGammaTwo_one_sqrt_three_balancedTree_one_three⟩

/-- Disproof of the universal biconditional statement of Theorem 1.4 (`\label{1.40}`,
`p-2-0325.tex:202-207`). -/
theorem not_theorem1_4 :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V]
        (T : SimpleGraph V) [DecidableRel T.Adj] (lam : ℝ),
        T.IsTree → pendantCount T = 3 → IsEigenvalue T lam →
          (T.eigenvalueMultiplicity lam = pendantCount T - 2 ↔ InGammaTwo 1 lam T)) := by
  intro h
  have hiff := h (BalancedTreeVertex 1 ![3]) (balancedTree 1 ![3]) (Real.sqrt 3)
    (balancedTree_isTree 1 ![3]) pendantCount_balancedTree_one_three
    isEigenvalue_balancedTree_one_three_sqrt_three
  refine not_inGammaTwo_one_sqrt_three_balancedTree_one_three (hiff.mp ?_)
  rw [eigenvalueMultiplicity_balancedTree_one_three_sqrt_three,
    pendantCount_balancedTree_one_three]

/-! ### 3. Refutation of Theorem 1.5 (Double Star $T_6$ at $\lambda = 0$) -/

/-- The $6$-vertex double star $T_6$ obtained by joining the central vertices of two copies of $P_3$
by a bridge. -/
abbrev doubleStarSix : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  bridgeJoin (pathGraph 3) (pathGraph 3) 1 1

/-- The $6$-vertex double star $T_6$ (`doubleStarSix`) is a tree. -/
theorem doubleStarSix_isTree : doubleStarSix.IsTree :=
  bridgeJoin_isTree (isTree_pathGraph_add_one 2) (isTree_pathGraph_add_one 2) 1 1

/-- The $6$-vertex double star $T_6$ has pendant count $p(T_6) = 4$. -/
theorem pendantCount_doubleStarSix : pendantCount doubleStarSix = 4 := by
  rw [pendantCount_eq_ite_card_filter]
  simp only [degree_bridgeJoin_eq]
  decide

/-- The $6$-vertex double star $T_6$ has major vertex count $\gamma(T_6) = 2$. -/
theorem majorCount_doubleStarSix : majorCount doubleStarSix = 2 := by
  rw [majorCount_eq_card_filter]
  simp only [degree_bridgeJoin_eq]
  decide

/-- Monic adjacency characteristic polynomial of `pathGraph 3` over `ℝ`. -/
theorem charpoly_adjMatrix_pathGraph_three :
    ((pathGraph 3).adjMatrix ℝ).charpoly = Polynomial.X ^ 3 - 2 * Polynomial.X := by
  rw [charpoly_adjMatrix_pathGraph_add_two (R := ℝ) 1, charpoly_adjMatrix_pathGraph_two,
    charpoly_adjMatrix_pathGraph_one]
  ring

private lemma charpoly_adjMatrix_induce_pathGraph_three_ne_one :
    (((pathGraph 3).induce {v : Fin 3 | v ≠ 1}).adjMatrix ℝ).charpoly = Polynomial.X ^ 2 := by
  rw [charpoly_adjMatrix_eq_X_pow_of_no_adj _ (by decide)]
  have hcard : Fintype.card {v : Fin 3 | v ≠ 1} = 2 := by decide
  rw [hcard]

/-- Monic adjacency characteristic polynomial of the $6$-vertex double star $T_6$. -/
theorem charpoly_adjMatrix_doubleStarSix :
    (doubleStarSix.adjMatrix ℝ).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 4) := by
  rw [charpoly_adjMatrix_bridgeJoin, charpoly_adjMatrix_pathGraph_three,
    charpoly_adjMatrix_induce_pathGraph_three_ne_one]
  ring

/-- The eigenvalue $\lambda = 0$ of $T_6$ (`doubleStarSix`) has multiplicity $m(T_6, 0) = 2$. -/
theorem eigenvalueMultiplicity_doubleStarSix_zero :
    doubleStarSix.eigenvalueMultiplicity 0 = 2 := by
  refine eigenvalueMultiplicity_eq_of_charpoly_eq_mul doubleStarSix 0 2
    (Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 4) ?_ ?_
  · rw [charpoly_adjMatrix_doubleStarSix, map_zero, sub_zero]
  · simp

/-- $\lambda = 0$ is an adjacency eigenvalue of $T_6$ (`doubleStarSix`). -/
theorem isEigenvalue_doubleStarSix_zero : IsEigenvalue doubleStarSix 0 := by
  rw [isEigenvalue_iff_pos_eigenvalueMultiplicity, eigenvalueMultiplicity_doubleStarSix_zero]
  exact Nat.zero_lt_two

/-- The $6$-vertex double star $T_6$ does not belong to $\Gamma^2_{\gamma(T_6)}(0)$. -/
theorem not_inGammaTwo_two_zero_doubleStarSix :
    ¬ InGammaTwo (majorCount doubleStarSix) 0 doubleStarSix := by
  rw [majorCount_doubleStarSix]
  intro h
  rcases (inGammaTwo_two_iff 0 doubleStarSix).mp h with ⟨_, _, w, hw, hcases⟩
  rw [isMajorVertex_iff] at hw
  obtain ⟨C₁, hmaj₁⟩ :
      ∃ C₁ : (deleteVertex doubleStarSix w).ConnectedComponent,
        majorCount C₁.toSimpleGraph = 1 := by
    rcases hcases with ⟨_, C₁, hC₁, _⟩ | ⟨C₁, hC₁, _⟩
    · exact ⟨C₁, ((inGammaTwo_one_iff 0 C₁.toSimpleGraph).mp hC₁).2.1⟩
    · exact ⟨C₁, ((inGamma_succ_iff 0 0 C₁.toSimpleGraph).mp hC₁).2.1⟩
  obtain ⟨x, hx⟩ := exists_three_le_degree_of_majorCount_eq_one (deleteVertex doubleStarSix w) C₁
    hmaj₁
  have hle : ∀ u : Fin 3 ⊕ Fin 3, 3 ≤ doubleStarSix.degree u →
      ∀ y : {v : Fin 3 ⊕ Fin 3 // v ≠ u}, (deleteVertex doubleStarSix u).degree y ≤ 2 := by
    simp only [degree_deleteVertex_bridgeJoin_eq_card_filter, degree_bridgeJoin_eq]
    decide
  have hx_le := hle w hw x
  omega

/-- The $6$-vertex double star $T_6$ does not belong even to `InGammaTwoRepaired 2 0`. -/
theorem not_inGammaTwoRepaired_two_zero_doubleStarSix :
    ¬ InGammaTwoRepaired (majorCount doubleStarSix) 0 doubleStarSix := by
  rw [majorCount_doubleStarSix]
  intro h
  rcases (inGammaTwoRepaired_add_two_iff 0 0 doubleStarSix).mp h with ⟨_, _, w, hw, hcases⟩
  rw [isMajorVertex_iff] at hw
  obtain ⟨C₁, hmaj₁⟩ :
      ∃ C₁ : (deleteVertex doubleStarSix w).ConnectedComponent,
        majorCount C₁.toSimpleGraph = 1 := by
    rcases hcases with ⟨_, C₁, hC₁, _⟩ | ⟨C₁, hC₁, _⟩ | ⟨_, C₁, _, _, hC₁, _⟩
    · exact ⟨C₁, ((inGammaTwo_one_iff 0 C₁.toSimpleGraph).mp
        ((inGammaTwoRepaired_one_iff 0 C₁.toSimpleGraph).mp hC₁).1).2.1⟩
    · exact ⟨C₁, ((inGamma_succ_iff 0 0 C₁.toSimpleGraph).mp hC₁).2.1⟩
    · exact ⟨C₁, ((inGamma_succ_iff 0 0 C₁.toSimpleGraph).mp hC₁).2.1⟩
  obtain ⟨x, hx⟩ := exists_three_le_degree_of_majorCount_eq_one (deleteVertex doubleStarSix w) C₁
    hmaj₁
  have hle : ∀ u : Fin 3 ⊕ Fin 3, 3 ≤ doubleStarSix.degree u →
      ∀ y : {v : Fin 3 ⊕ Fin 3 // v ≠ u}, (deleteVertex doubleStarSix u).degree y ≤ 2 := by
    simp only [degree_deleteVertex_bridgeJoin_eq_card_filter, degree_bridgeJoin_eq]
    decide
  have hx_le := hle w hw x
  omega

/-- The standing hypotheses of Theorem 1.5 (`p-2-0325.tex:209-215`) are jointly non-vacuous on
$T_6$ (`doubleStarSix`) at $\lambda = 0$. -/
theorem theorem1_5_standing_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (T : SimpleGraph V) (_ : DecidableRel T.Adj) (lam : ℝ),
      T.IsTree ∧ 4 ≤ pendantCount T ∧ IsEigenvalue T lam ∧
        T.eigenvalueMultiplicity lam = pendantCount T - 2 :=
  ⟨Fin 3 ⊕ Fin 3, inferInstance, inferInstance, doubleStarSix, inferInstance, 0,
    doubleStarSix_isTree, by rw [pendantCount_doubleStarSix], isEigenvalue_doubleStarSix_zero,
    by rw [eigenvalueMultiplicity_doubleStarSix_zero, pendantCount_doubleStarSix]⟩

/-- Counterexample to the necessity (`only if`) direction of Theorem 1.5 (`\label{1.4}`,
`p-2-0325.tex:209-215`): there exists a tree $T$ with $p(T) \ge 4$ and eigenvalue $\lambda$
satisfying $m(T, \lambda) = p(T) - 2$, yet $T \notin \Gamma^2_{\gamma(T)}(\lambda)$. -/
theorem not_theorem1_5_only_if :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (T : SimpleGraph V) (_ : DecidableRel T.Adj) (lam : ℝ),
      T.IsTree ∧ 4 ≤ pendantCount T ∧ IsEigenvalue T lam ∧
        T.eigenvalueMultiplicity lam = pendantCount T - 2 ∧
          ¬ InGammaTwo (majorCount T) lam T :=
  ⟨Fin 3 ⊕ Fin 3, inferInstance, inferInstance, doubleStarSix, inferInstance, 0,
    doubleStarSix_isTree, by rw [pendantCount_doubleStarSix], isEigenvalue_doubleStarSix_zero,
    by rw [eigenvalueMultiplicity_doubleStarSix_zero, pendantCount_doubleStarSix],
    not_inGammaTwo_two_zero_doubleStarSix⟩

/-- Disproof of the universal biconditional statement of Theorem 1.5 (`\label{1.4}`,
`p-2-0325.tex:209-215`). -/
theorem not_theorem1_5 :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V]
        (T : SimpleGraph V) [DecidableRel T.Adj] (lam : ℝ),
        T.IsTree → 4 ≤ pendantCount T → IsEigenvalue T lam →
          (T.eigenvalueMultiplicity lam = pendantCount T - 2 ↔
            InGammaTwo (majorCount T) lam T)) := by
  intro h
  have hiff := h (Fin 3 ⊕ Fin 3) doubleStarSix 0 doubleStarSix_isTree
    (by rw [pendantCount_doubleStarSix]) isEigenvalue_doubleStarSix_zero
  refine not_inGammaTwo_two_zero_doubleStarSix (hiff.mp ?_)
  rw [eigenvalueMultiplicity_doubleStarSix_zero, pendantCount_doubleStarSix]

/-! ### 4. Refutation of Claim 3 ($8$-Vertex Bridge Tree $T_8$ at $\lambda = 0$) -/

/-- The $8$-vertex tree $T_8$ obtained by joining the center vertex `1` of `pathGraph 3` to the
center vertex `2` of `pathGraph 5`. -/
abbrev claim3CounterexampleTree : SimpleGraph (Fin 3 ⊕ Fin 5) :=
  bridgeJoin (pathGraph 3) (pathGraph 5) 1 2

/-- The $8$-vertex tree $T_8$ (`claim3CounterexampleTree`) is a tree. -/
theorem claim3CounterexampleTree_isTree : claim3CounterexampleTree.IsTree :=
  bridgeJoin_isTree (isTree_pathGraph_add_one 2) (isTree_pathGraph_add_one 4) 1 2

/-- The $8$-vertex tree $T_8$ (`claim3CounterexampleTree`) has pendant count $p(T_8) = 4$. -/
theorem pendantCount_claim3CounterexampleTree : pendantCount claim3CounterexampleTree = 4 := by
  rw [pendantCount_eq_ite_card_filter]
  simp only [degree_bridgeJoin_eq]
  decide

/-- The $8$-vertex tree $T_8$ (`claim3CounterexampleTree`) has major vertex count
$\gamma(T_8) = 2$. -/
theorem majorCount_claim3CounterexampleTree : majorCount claim3CounterexampleTree = 2 := by
  rw [majorCount_eq_card_filter]
  simp only [degree_bridgeJoin_eq]
  decide

/-- Monic adjacency characteristic polynomial of `pathGraph 4` over `ℝ`. -/
theorem charpoly_adjMatrix_pathGraph_four :
    ((pathGraph 4).adjMatrix ℝ).charpoly = Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
  rw [charpoly_adjMatrix_pathGraph_add_two (R := ℝ) 2, charpoly_adjMatrix_pathGraph_three,
    charpoly_adjMatrix_pathGraph_two]
  ring

/-- Monic adjacency characteristic polynomial of `pathGraph 5` over `ℝ`. -/
theorem charpoly_adjMatrix_pathGraph_five :
    ((pathGraph 5).adjMatrix ℝ).charpoly =
      Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 + 3 * Polynomial.X := by
  rw [charpoly_adjMatrix_pathGraph_add_two (R := ℝ) 3, charpoly_adjMatrix_pathGraph_four,
    charpoly_adjMatrix_pathGraph_three]
  ring

private def inducePathGraphFiveNeTwoIso :
    (pathGraph 5).induce {w : Fin 5 | w ≠ 2} ≃g pathGraph 2 ⊕g pathGraph 2 where
  toFun x :=
    if x.1 = 0 then .inl 0
    else if x.1 = 1 then .inl 1
    else if x.1 = 3 then .inr 0
    else .inr 1
  invFun y :=
    match y with
    | .inl 0 => ⟨0, by decide⟩
    | .inl 1 => ⟨1, by decide⟩
    | .inr 0 => ⟨3, by decide⟩
    | .inr 1 => ⟨4, by decide⟩
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

private lemma charpoly_adjMatrix_induce_pathGraph_five_ne_two :
    (((pathGraph 5).induce {w : Fin 5 | w ≠ 2}).adjMatrix ℝ).charpoly =
      (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 - 1) := by
  rw [inducePathGraphFiveNeTwoIso.charpoly_adjMatrix_eq ℝ, charpoly_adjMatrix_sum,
    charpoly_adjMatrix_pathGraph_two]

/-- Monic adjacency characteristic polynomial of the $8$-vertex tree $T_8$
(`claim3CounterexampleTree`). -/
theorem charpoly_adjMatrix_claim3CounterexampleTree :
    (claim3CounterexampleTree.adjMatrix ℝ).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X ^ 6 - 7 * Polynomial.X ^ 4 + 13 * Polynomial.X ^ 2 - 7) := by
  rw [charpoly_adjMatrix_bridgeJoin, charpoly_adjMatrix_pathGraph_three,
    charpoly_adjMatrix_pathGraph_five, charpoly_adjMatrix_induce_pathGraph_three_ne_one,
    charpoly_adjMatrix_induce_pathGraph_five_ne_two]
  ring

/-- The eigenvalue $\lambda = 0$ of $T_8$ (`claim3CounterexampleTree`) has multiplicity
$m(T_8, 0) = 2$. -/
theorem eigenvalueMultiplicity_claim3CounterexampleTree_zero :
    claim3CounterexampleTree.eigenvalueMultiplicity 0 = 2 := by
  refine eigenvalueMultiplicity_eq_of_charpoly_eq_mul claim3CounterexampleTree 0 2
    (Polynomial.X ^ 6 - 7 * Polynomial.X ^ 4 + 13 * Polynomial.X ^ 2 - 7) ?_ ?_
  · rw [charpoly_adjMatrix_claim3CounterexampleTree, map_zero, sub_zero]
  · simp

/-- $\lambda = 0$ is an adjacency eigenvalue of $T_8$ (`claim3CounterexampleTree`). -/
theorem isEigenvalue_claim3CounterexampleTree_zero :
    IsEigenvalue claim3CounterexampleTree 0 := by
  rw [isEigenvalue_iff_pos_eigenvalueMultiplicity,
    eigenvalueMultiplicity_claim3CounterexampleTree_zero]
  exact Nat.zero_lt_two

/-- The vertex $w = \mathrm{inr}\ 2$ is a major vertex of $T_8$ (`claim3CounterexampleTree`) of
degree $3$. -/
theorem isMajorVertex_claim3CounterexampleTree_inr_two :
    IsMajorVertex claim3CounterexampleTree (.inr 2) := by
  rw [isMajorVertex_iff, degree_bridgeJoin_eq]
  decide

/-- The graph $P_2$ (`pathGraph 2`) has pendant count $p(P_2) = 2$. -/
theorem pendantCount_pathGraph_two : pendantCount (pathGraph 2) = 2 := by
  rw [pendantCount_eq_ite_card_filter]
  decide

/-- $\lambda = 0$ has multiplicity $m(P_2, 0) = 0$ in `pathGraph 2`. -/
theorem eigenvalueMultiplicity_pathGraph_two_zero :
    (pathGraph 2).eigenvalueMultiplicity 0 = 0 := by
  refine eigenvalueMultiplicity_eq_of_charpoly_eq_mul (pathGraph 2) 0 0
    (Polynomial.X ^ 2 - 1) ?_ ?_
  · rw [charpoly_adjMatrix_pathGraph_two, pow_zero, one_mul]
  · simp

private abbrev claim3DeletedGraph : SimpleGraph {v : Fin 3 ⊕ Fin 5 // v ≠ .inr 2} :=
  deleteVertex claim3CounterexampleTree (.inr 2)

private abbrev claim3V0 : {v : Fin 3 ⊕ Fin 5 // v ≠ .inr 2} := ⟨.inr 0, by decide⟩
private abbrev claim3V1 : {v : Fin 3 ⊕ Fin 5 // v ≠ .inr 2} := ⟨.inr 1, by decide⟩
private abbrev claim3V3 : {v : Fin 3 ⊕ Fin 5 // v ≠ .inr 2} := ⟨.inr 3, by decide⟩
private abbrev claim3V4 : {v : Fin 3 ⊕ Fin 5 // v ≠ .inr 2} := ⟨.inr 4, by decide⟩
private abbrev claim3U0 : {v : Fin 3 ⊕ Fin 5 // v ≠ .inr 2} := ⟨.inl 0, by decide⟩
private abbrev claim3U1 : {v : Fin 3 ⊕ Fin 5 // v ≠ .inr 2} := ⟨.inl 1, by decide⟩
private abbrev claim3U2 : {v : Fin 3 ⊕ Fin 5 // v ≠ .inr 2} := ⟨.inl 2, by decide⟩

private def claim3Comp1IsoPathGraphTwo :
    (claim3DeletedGraph.connectedComponentMk claim3V0).toSimpleGraph ≃g pathGraph 2 :=
  connectedComponentIsoPathGraphTwo claim3DeletedGraph claim3V0 claim3V1
    (by simp only [deleteVertex_adj, bridgeJoin_adj_iff]; decide)
    (by simp only [deleteVertex_adj, bridgeJoin_adj_iff]; decide)

private def claim3Comp2IsoPathGraphTwo :
    (claim3DeletedGraph.connectedComponentMk claim3V3).toSimpleGraph ≃g pathGraph 2 :=
  connectedComponentIsoPathGraphTwo claim3DeletedGraph claim3V3 claim3V4
    (by simp only [deleteVertex_adj, bridgeJoin_adj_iff]; decide)
    (by simp only [deleteVertex_adj, bridgeJoin_adj_iff]; decide)

private def claim3Comp3IsoPathGraphThree :
    (claim3DeletedGraph.connectedComponentMk claim3U0).toSimpleGraph ≃g pathGraph 3 :=
  connectedComponentIsoPathGraphThree claim3DeletedGraph claim3U0 claim3U1 claim3U2
    (by simp only [deleteVertex_adj, bridgeJoin_adj_iff]; decide)
    (by simp only [deleteVertex_adj, bridgeJoin_adj_iff]; decide)
    (by simp only [deleteVertex_adj, bridgeJoin_adj_iff]; decide)
    (by decide)
    (by
      intro x y
      simp only [deleteVertex_adj, bridgeJoin_adj_iff, Subtype.ext_iff]
      revert x y
      decide)

/-- Every connected component of $T_8 - (\mathrm{inr}\ 2)$ is a path graph. -/
theorem isPathGraph_component_deleteVertex_claim3CounterexampleTree
    (C : (deleteVertex claim3CounterexampleTree (.inr 2)).ConnectedComponent) :
    IsPathGraph C.toSimpleGraph := by
  induction C using ConnectedComponent.ind with
  | h x =>
    rw [isPathGraph_def]
    have hcases :
        (x = claim3V0 ∨ x = claim3V1) ∨
        (x = claim3V3 ∨ x = claim3V4) ∨
        (x = claim3U0 ∨ x = claim3U1 ∨ x = claim3U2) := by
      simp only [Subtype.ext_iff]
      revert x
      decide
    have hadj01 : claim3DeletedGraph.Adj claim3V0 claim3V1 := by
      simp only [deleteVertex_adj, bridgeJoin_adj_iff]; decide
    have hadj34 : claim3DeletedGraph.Adj claim3V3 claim3V4 := by
      simp only [deleteVertex_adj, bridgeJoin_adj_iff]; decide
    have hadj_u01 : claim3DeletedGraph.Adj claim3U0 claim3U1 := by
      simp only [deleteVertex_adj, bridgeJoin_adj_iff]; decide
    have hadj_u12 : claim3DeletedGraph.Adj claim3U1 claim3U2 := by
      simp only [deleteVertex_adj, bridgeJoin_adj_iff]; decide
    rcases hcases with (rfl | rfl) | (rfl | rfl) | (rfl | rfl | rfl)
    · exact ⟨2, by omega, ⟨claim3Comp1IsoPathGraphTwo⟩⟩
    · have hmk : claim3DeletedGraph.connectedComponentMk claim3V1 =
          claim3DeletedGraph.connectedComponentMk claim3V0 :=
        ConnectedComponent.eq.mpr hadj01.symm.reachable
      rw [hmk]
      exact ⟨2, by omega, ⟨claim3Comp1IsoPathGraphTwo⟩⟩
    · exact ⟨2, by omega, ⟨claim3Comp2IsoPathGraphTwo⟩⟩
    · have hmk : claim3DeletedGraph.connectedComponentMk claim3V4 =
          claim3DeletedGraph.connectedComponentMk claim3V3 :=
        ConnectedComponent.eq.mpr hadj34.symm.reachable
      rw [hmk]
      exact ⟨2, by omega, ⟨claim3Comp2IsoPathGraphTwo⟩⟩
    · exact ⟨3, by omega, ⟨claim3Comp3IsoPathGraphThree⟩⟩
    · have hmk : claim3DeletedGraph.connectedComponentMk claim3U1 =
          claim3DeletedGraph.connectedComponentMk claim3U0 :=
        ConnectedComponent.eq.mpr hadj_u01.symm.reachable
      rw [hmk]
      exact ⟨3, by omega, ⟨claim3Comp3IsoPathGraphThree⟩⟩
    · have hmk : claim3DeletedGraph.connectedComponentMk claim3U2 =
          claim3DeletedGraph.connectedComponentMk claim3U0 :=
        ConnectedComponent.eq.mpr (hadj_u12.symm.reachable.trans hadj_u01.symm.reachable)
      rw [hmk]
      exact ⟨3, by omega, ⟨claim3Comp3IsoPathGraphThree⟩⟩

private lemma claim3Comp1_ne_claim3Comp2 :
    claim3DeletedGraph.connectedComponentMk claim3V0 ≠
      claim3DeletedGraph.connectedComponentMk claim3V3 := by
  intro heq
  have hmem : claim3V0 ∈ (claim3DeletedGraph.connectedComponentMk claim3V3 : Set _) := by
    change claim3DeletedGraph.connectedComponentMk claim3V0 =
      claim3DeletedGraph.connectedComponentMk claim3V3
    exact heq
  have hclosed : ∀ x y, (x = claim3V3 ∨ x = claim3V4) → claim3DeletedGraph.Adj x y →
      (y = claim3V3 ∨ y = claim3V4) := by
    simp only [deleteVertex_adj, bridgeJoin_adj_iff]; decide
  have hv0 : claim3V0 = claim3V3 ∨ claim3V0 = claim3V4 :=
    mem_connectedComponentMk_imp claim3DeletedGraph claim3V3 _ (Or.inl rfl) hclosed hmem
  revert hv0
  decide

/-- The standing hypotheses of Claim 3 (`p-2-0325.tex:571-572`) are jointly non-vacuous on $T_8$
(`claim3CounterexampleTree`) at $\lambda = 0$ and $w = \mathrm{inr}\ 2$. -/
theorem claim3_standing_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (T : SimpleGraph V) (_ : DecidableRel T.Adj) (lam : ℝ) (w : V)
      (C₁ : (deleteVertex T w).ConnectedComponent) (_ : Fintype C₁),
      T.IsTree ∧ 4 ≤ pendantCount T ∧ IsEigenvalue T lam ∧
        T.eigenvalueMultiplicity lam = pendantCount T - 2 ∧
        IsMajorVertex T w ∧
        (∀ C : (deleteVertex T w).ConnectedComponent, IsPathGraph C.toSimpleGraph) ∧
        C₁.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C₁.toSimpleGraph - 2 := by
  let hfin₁ : Fintype (claim3DeletedGraph.connectedComponentMk claim3V0) :=
    Fintype.ofEquiv (Fin 2) claim3Comp1IsoPathGraphTwo.toEquiv.symm
  refine ⟨Fin 3 ⊕ Fin 5, inferInstance, inferInstance, claim3CounterexampleTree, inferInstance,
    0, .inr 2, claim3DeletedGraph.connectedComponentMk claim3V0, hfin₁,
    claim3CounterexampleTree_isTree, by rw [pendantCount_claim3CounterexampleTree],
    isEigenvalue_claim3CounterexampleTree_zero,
    by rw [eigenvalueMultiplicity_claim3CounterexampleTree_zero,
      pendantCount_claim3CounterexampleTree],
    isMajorVertex_claim3CounterexampleTree_inr_two,
    isPathGraph_component_deleteVertex_claim3CounterexampleTree, ?_⟩
  have hmult := @SimpleGraph.Iso.eigenvalueMultiplicity_eq _ hfin₁ _ _ _ _ _ _ _ _
    claim3Comp1IsoPathGraphTwo 0
  rw [hmult, Iso.pendantCount_eq claim3Comp1IsoPathGraphTwo,
    eigenvalueMultiplicity_pathGraph_two_zero, pendantCount_pathGraph_two]

/-- Concrete counterexample to Claim 3 (`p-2-0325.tex:571-572`): in $T_8$
(`claim3CounterexampleTree`) at $\lambda = 0$ and peripheral major vertex $w = \mathrm{inr}\ 2$,
every component of $T_8 - w$ is a path and two distinct components $C_1, C_2 \simeq P_2$ both have
$m(C_i, 0) = 0 = p(C_i) - 2 \neq p(C_i) - 1$. -/
theorem not_claim3_witness :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (T : SimpleGraph V) (_ : DecidableRel T.Adj) (lam : ℝ) (w : V)
      (C₁ C₂ : (deleteVertex T w).ConnectedComponent) (_ : Fintype C₁) (_ : Fintype C₂),
      T.IsTree ∧ 4 ≤ pendantCount T ∧ IsEigenvalue T lam ∧
        T.eigenvalueMultiplicity lam = pendantCount T - 2 ∧
        IsMajorVertex T w ∧
        (∀ C : (deleteVertex T w).ConnectedComponent, IsPathGraph C.toSimpleGraph) ∧
        C₁ ≠ C₂ ∧
        C₁.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C₁.toSimpleGraph - 2 ∧
        C₂.toSimpleGraph.eigenvalueMultiplicity lam ≠ pendantCount C₂.toSimpleGraph - 1 := by
  let hfin₁ : Fintype (claim3DeletedGraph.connectedComponentMk claim3V0) :=
    Fintype.ofEquiv (Fin 2) claim3Comp1IsoPathGraphTwo.toEquiv.symm
  let hfin₂ : Fintype (claim3DeletedGraph.connectedComponentMk claim3V3) :=
    Fintype.ofEquiv (Fin 2) claim3Comp2IsoPathGraphTwo.toEquiv.symm
  refine ⟨Fin 3 ⊕ Fin 5, inferInstance, inferInstance, claim3CounterexampleTree, inferInstance,
    0, .inr 2, claim3DeletedGraph.connectedComponentMk claim3V0,
    claim3DeletedGraph.connectedComponentMk claim3V3, hfin₁, hfin₂,
    claim3CounterexampleTree_isTree, by rw [pendantCount_claim3CounterexampleTree],
    isEigenvalue_claim3CounterexampleTree_zero,
    by rw [eigenvalueMultiplicity_claim3CounterexampleTree_zero,
      pendantCount_claim3CounterexampleTree],
    isMajorVertex_claim3CounterexampleTree_inr_two,
    isPathGraph_component_deleteVertex_claim3CounterexampleTree,
    claim3Comp1_ne_claim3Comp2, ?_, ?_⟩
  · have hmult₁ := @SimpleGraph.Iso.eigenvalueMultiplicity_eq _ hfin₁ _ _ _ _ _ _ _ _
      claim3Comp1IsoPathGraphTwo 0
    rw [hmult₁, Iso.pendantCount_eq claim3Comp1IsoPathGraphTwo,
      eigenvalueMultiplicity_pathGraph_two_zero, pendantCount_pathGraph_two]
  · have hmult₂ := @SimpleGraph.Iso.eigenvalueMultiplicity_eq _ hfin₂ _ _ _ _ _ _ _ _
      claim3Comp2IsoPathGraphTwo 0
    rw [hmult₂, Iso.pendantCount_eq claim3Comp2IsoPathGraphTwo,
      eigenvalueMultiplicity_pathGraph_two_zero, pendantCount_pathGraph_two]
    decide

/-- Disproof of Claim 3 (`p-2-0325.tex:571-572`). -/
theorem not_claim3 :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V]
        (T : SimpleGraph V) [DecidableRel T.Adj] (lam : ℝ) (w : V)
        (C₁ C₂ : (deleteVertex T w).ConnectedComponent) [Fintype C₁] [Fintype C₂],
        T.IsTree → 4 ≤ pendantCount T → IsEigenvalue T lam →
          T.eigenvalueMultiplicity lam = pendantCount T - 2 →
          IsMajorVertex T w →
          (∀ C : (deleteVertex T w).ConnectedComponent, IsPathGraph C.toSimpleGraph) →
          C₁ ≠ C₂ →
          C₁.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C₁.toSimpleGraph - 2 →
          C₂.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C₂.toSimpleGraph - 1) := by
  intro h
  rcases not_claim3_witness with
    ⟨V, hfin, hdec, T, hadj, lam, w, C₁, C₂, hfin₁, hfin₂,
      hT, hp, hlam, hm, hw, hpath, hne, hC₁, hC₂⟩
  exact hC₂ (@h V hfin hdec T hadj lam w C₁ C₂ hfin₁ hfin₂ hT hp hlam hm hw hpath hne hC₁)

/-! ### 5. Refutation of Literal Theorem 1.5 ("If" Direction) at $\lambda = 1$ -/

/-- A pendant leaf of the star $K_{1,3}$ (`balancedTree 1 ![3]`). -/
abbrev k13Leaf0 : BalancedTreeVertex 1 ![3] := ⟨1, ⟨0, by decide⟩⟩

/-- The $9$-vertex tree $T_9$ obtained by joining the pendant leaf `k13Leaf0` of $K_{1,3}$
(`balancedTree 1 ![3]`) to the center vertex `2` of `pathGraph 5`. It satisfies $p(T_9) = 4$,
$\gamma(T_9) = 2$, $\lambda = 1$ is an eigenvalue of $T_9$, and $T_9 \in \Gamma^2_2(1)$, yet
$m(T_9, 1) = 1 \neq 2 = p(T_9) - 2$. -/
abbrev theorem1_5IfCounterexample : SimpleGraph (BalancedTreeVertex 1 ![3] ⊕ Fin 5) :=
  bridgeJoin (balancedTree 1 ![3]) (pathGraph 5) k13Leaf0 2

/-- The $9$-vertex tree $T_9$ (`theorem1_5IfCounterexample`) is a tree. -/
theorem theorem1_5IfCounterexample_isTree : theorem1_5IfCounterexample.IsTree :=
  bridgeJoin_isTree (balancedTree_isTree 1 ![3]) (isTree_pathGraph_add_one 4) k13Leaf0 2

/-- The $9$-vertex tree $T_9$ (`theorem1_5IfCounterexample`) has pendant count $p(T_9) = 4$. -/
theorem pendantCount_theorem1_5IfCounterexample :
    pendantCount theorem1_5IfCounterexample = 4 := by
  rw [pendantCount_eq_ite_card_filter]
  simp only [degree_bridgeJoin_eq]
  decide

/-- The $9$-vertex tree $T_9$ (`theorem1_5IfCounterexample`) has major vertex count
$\gamma(T_9) = 2$. -/
theorem majorCount_theorem1_5IfCounterexample :
    majorCount theorem1_5IfCounterexample = 2 := by
  rw [majorCount_eq_card_filter]
  simp only [degree_bridgeJoin_eq]
  decide

private def induceK13NeLeaf0Iso :
    (balancedTree 1 ![3]).induce {v : BalancedTreeVertex 1 ![3] | v ≠ k13Leaf0} ≃g pathGraph 3
    where
  toFun x :=
    if x.1 = ⟨1, ⟨1, by decide⟩⟩ then 0
    else if x.1 = balancedTreeRoot 1 ![3] then 1
    else 2
  invFun i :=
    match i with
    | 0 => ⟨⟨1, ⟨1, by decide⟩⟩, by decide⟩
    | 1 => ⟨balancedTreeRoot 1 ![3], by decide⟩
    | 2 => ⟨⟨1, ⟨2, by decide⟩⟩, by decide⟩
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

private lemma charpoly_adjMatrix_induce_k13_ne_leaf0 :
    (((balancedTree 1 ![3]).induce
        {v : BalancedTreeVertex 1 ![3] | v ≠ k13Leaf0}).adjMatrix ℝ).charpoly =
      Polynomial.X ^ 3 - 2 * Polynomial.X := by
  rw [induceK13NeLeaf0Iso.charpoly_adjMatrix_eq ℝ, charpoly_adjMatrix_pathGraph_three]

/-- Monic adjacency characteristic polynomial of the $9$-vertex tree $T_9$
(`theorem1_5IfCounterexample`). -/
theorem charpoly_adjMatrix_theorem1_5IfCounterexample :
    (theorem1_5IfCounterexample.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) *
        ((Polynomial.X + Polynomial.C (1 : ℝ)) *
          (Polynomial.X ^ 3 * (Polynomial.X ^ 2 - 3) ^ 2 -
            (Polynomial.X ^ 3 - 2 * Polynomial.X) * (Polynomial.X ^ 2 - 1))) := by
  rw [charpoly_adjMatrix_bridgeJoin, charpoly_adjMatrix_balancedTree_one_three,
    charpoly_adjMatrix_pathGraph_five, charpoly_adjMatrix_induce_k13_ne_leaf0,
    charpoly_adjMatrix_induce_pathGraph_five_ne_two]
  simp only [map_one]
  ring

/-- The eigenvalue $\lambda = 1$ of $T_9$ (`theorem1_5IfCounterexample`) has multiplicity
$m(T_9, 1) = 1$. -/
theorem eigenvalueMultiplicity_theorem1_5IfCounterexample_one :
    theorem1_5IfCounterexample.eigenvalueMultiplicity 1 = 1 := by
  refine eigenvalueMultiplicity_eq_of_charpoly_eq_mul theorem1_5IfCounterexample 1 1
    ((Polynomial.X + Polynomial.C (1 : ℝ)) *
      (Polynomial.X ^ 3 * (Polynomial.X ^ 2 - 3) ^ 2 -
        (Polynomial.X ^ 3 - 2 * Polynomial.X) * (Polynomial.X ^ 2 - 1))) ?_ ?_
  · rw [charpoly_adjMatrix_theorem1_5IfCounterexample, pow_one]
  · norm_num [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]

/-- $\lambda = 1$ is an adjacency eigenvalue of $T_9$ (`theorem1_5IfCounterexample`). -/
theorem isEigenvalue_theorem1_5IfCounterexample_one :
    IsEigenvalue theorem1_5IfCounterexample 1 := by
  rw [isEigenvalue_iff_pos_eigenvalueMultiplicity,
    eigenvalueMultiplicity_theorem1_5IfCounterexample_one]
  exact Nat.zero_lt_one

/-- The coprime cosine parameters of $\lambda = 1 = 2\cos(\pi/3)$ are $(i, m) = (1, 2)$. -/
theorem isCosineParam_one_two_one : IsCosineParam 1 2 1 := by
  rw [isCosineParam_def]
  refine ⟨le_rfl, by norm_num, by decide, ?_⟩
  push_cast
  have harg : (1 : ℝ) * Real.pi / (2 + 1) = Real.pi / 3 := by ring
  rw [harg, Real.cos_pi_div_three]
  ring

private lemma inGammaZero_one_pathGraph_two : InGammaZero 1 (pathGraph 2) := by
  rw [inGammaZero_def]
  exact ⟨1, 2, 2, isCosineParam_one_two_one, by omega, by decide, ⟨Iso.refl⟩⟩

private lemma inGammaTwoZero_one_of_card_eq_one {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hcard : Fintype.card W = 1) :
    InGammaTwoZero 1 H := by
  have hsubW : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hcard_del : Fintype.card {x : Fin 2 // x ≠ (0 : Fin 2)} = 1 := by decide
  have hsubD : Subsingleton {x : Fin 2 // x ≠ (0 : Fin 2)} :=
    Fintype.card_le_one_iff_subsingleton.mp hcard_del.le
  let e : W ≃ {x : Fin 2 // x ≠ (0 : Fin 2)} :=
    Fintype.equivOfCardEq (hcard.trans hcard_del.symm)
  let eG : H ≃g deleteVertex (pathGraph 2) (0 : Fin 2) :=
    { toEquiv := e
      map_rel_iff' := @fun u v ↦ by
        rw [Subsingleton.elim u v, Subsingleton.elim (e v) (e v)]
        simp }
  have hp : IsPendantVertex (pathGraph 2) (0 : Fin 2) :=
    (isPendantVertex_iff_degree (pathGraph 2) 0).mpr (Or.inl (by decide))
  have hT : H.IsTree := by
    let e1 : H ≃g pathGraph 1 :=
      { toEquiv := Fintype.equivFinOfCardEq hcard
        map_rel_iff' := @fun u v ↦ by rw [Subsingleton.elim u v]; simp }
    exact e1.isTree_iff.mpr (isTree_pathGraph.mpr (by decide))
  rw [inGammaTwoZero_def]
  exact ⟨hT, 2, 0, inGammaZero_one_pathGraph_two, hp, ⟨eG⟩⟩

private lemma inGammaTwo_one_one_k13 : InGammaTwo 1 1 (balancedTree 1 ![3]) := by
  classical
  rw [inGammaTwo_one_iff]
  have hT : (balancedTree 1 ![3]).IsTree := balancedTree_isTree 1 ![3]
  have hmaj : majorCount (balancedTree 1 ![3]) = 1 := by
    rw [majorCount_eq_card_filter]; decide
  let w₁ : BalancedTreeVertex 1 ![3] := balancedTreeRoot 1 ![3]
  have hw₁ : IsMajorVertex (balancedTree 1 ![3]) w₁ := by
    rw [isMajorVertex_iff]; decide
  have hno : ∀ x y : {v : BalancedTreeVertex 1 ![3] // v ≠ w₁},
      ¬ (deleteVertex (balancedTree 1 ![3]) w₁).Adj x y := by
    simp only [deleteVertex_adj]; decide
  have hcard : ∀ C : (deleteVertex (balancedTree 1 ![3]) w₁).ConnectedComponent,
      Fintype.card C = 1 := fun C ↦ card_connectedComponent_eq_one_of_no_adj _ hno C
  have hnum : numComponents (deleteVertex (balancedTree 1 ![3]) w₁) = 3 := by
    let G₁ := deleteVertex (balancedTree 1 ![3]) w₁
    have hwalk : ∀ {a b : {v : BalancedTreeVertex 1 ![3] // v ≠ w₁}},
        G₁.Reachable a b → a = b := by
      rintro a b ⟨w⟩
      cases w with
      | nil => rfl
      | @cons _ _ _ hadj _ => exact False.elim (hno _ _ hadj)
    let eC : {v : BalancedTreeVertex 1 ![3] // v ≠ w₁} ≃ G₁.ConnectedComponent :=
      { toFun := G₁.connectedComponentMk
        invFun := fun C ↦ C.exists_rep.choose
        left_inv := fun x ↦
          hwalk (ConnectedComponent.exact (G₁.connectedComponentMk x).exists_rep.choose_spec)
        right_inv := fun C ↦ C.exists_rep.choose_spec }
    rw [numComponents_def, ← Nat.card_congr eC, Nat.card_eq_fintype_card]
    decide
  refine ⟨hT, hmaj, w₁, hw₁, ?_, Or.inl ⟨hnum, ?_⟩⟩
  · intro C
    rw [attachesAtPendant_def]
    intro u _
    exact isPendantVertex_of_card_eq_one C.toSimpleGraph (hcard C) u
  · intro C
    exact inGammaTwoZero_one_of_card_eq_one C.toSimpleGraph (hcard C)

private lemma connectedComponent_map_symm_self' {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (C : G.ConnectedComponent) :
    (C.map e.toHom).map e.symm.toHom = C := by
  rw [ConnectedComponent.map_comp,
    show e.symm.toHom.comp e.toHom = SimpleGraph.Hom.id from
      RelHom.ext fun a ↦ e.symm_apply_apply a,
    ConnectedComponent.map_id]

private def isoConnectedComponent' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : G.ConnectedComponent) :
    C.toSimpleGraph ≃g (C.map e.toHom).toSimpleGraph where
  toFun x := ⟨e x.1, ((C.map e.toHom).mem_supp_iff _).mpr (by
    change H.connectedComponentMk (e.toHom x.1) = C.map e.toHom
    rw [← ConnectedComponent.map_mk, (C.mem_supp_iff x.1).mp x.2])⟩
  invFun y := ⟨e.symm y.1, (C.mem_supp_iff _).mpr (by
    have hmk : H.connectedComponentMk y.1 = C.map e.toHom :=
      ((C.map e.toHom).mem_supp_iff y.1).mp y.2
    have hcomp := congrArg (ConnectedComponent.map e.symm.toHom) hmk
    rwa [ConnectedComponent.map_mk, connectedComponent_map_symm_self'] at hcomp)⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_rel_iff' := e.map_rel_iff

private lemma iso_inGammaTwoZero' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {lam : ℝ} (h : InGammaTwoZero lam H) :
    InGammaTwoZero lam G := by
  rw [inGammaTwoZero_def] at h ⊢
  rcases h with ⟨hT, n, v, hgz, hp, ⟨e'⟩⟩
  exact ⟨e.isTree_iff.mpr hT, n, v, hgz, hp, ⟨e.trans e'⟩⟩

private lemma iso_inGammaZero' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {lam : ℝ} (h : InGammaZero lam H) :
    InGammaZero lam G := by
  rw [inGammaZero_def] at h ⊢
  rcases h with ⟨i, m, n, hcos, hn, hmod, ⟨e'⟩⟩
  exact ⟨i, m, n, hcos, hn, hmod, ⟨e.trans e'⟩⟩

private lemma iso_inGammaTwo_one {lam : ℝ} {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (h : InGammaTwo 1 lam H) :
    InGammaTwo 1 lam G := by
  rw [inGammaTwo_one_iff] at h ⊢
  rcases h with ⟨hT, hmaj, w, hw, hpend, hcases⟩
  obtain ⟨v, rfl⟩ := e.surjective w
  let f : deleteVertex G v ≃g deleteVertex H (e v) := e.deleteVertex v
  have hpend' : ∀ C : (deleteVertex G v).ConnectedComponent, AttachesAtPendant G v C := by
    intro C
    let g := isoConnectedComponent' f C
    rw [attachesAtPendant_def]
    intro u hadj
    have hadj' : H.Adj (e v) (g u).1.1 := e.map_rel_iff.mpr hadj
    have hp' := (attachesAtPendant_def H (e v) (C.map f.toHom)).mp (hpend _) (g u) hadj'
    exact (Iso.isPendantVertex_iff g u).mpr hp'
  refine ⟨e.isTree_iff.mpr hT, (Iso.majorCount_eq e).trans hmaj, v,
    (Iso.isMajorVertex_iff e v).mpr hw, hpend', ?_⟩
  rcases hcases with ⟨hnum, hall⟩ | ⟨C₁, hC₁, hrest⟩
  · left
    let eC : (deleteVertex G v).ConnectedComponent ≃
        (deleteVertex H (e v)).ConnectedComponent :=
      { toFun := ConnectedComponent.map f.toHom
        invFun := ConnectedComponent.map f.symm.toHom
        left_inv := connectedComponent_map_symm_self' f
        right_inv := connectedComponent_map_symm_self' f.symm }
    have hnum' : numComponents (deleteVertex G v) = 3 := by
      rw [numComponents_def, Nat.card_congr eC, ← numComponents_def, hnum]
    exact ⟨hnum', fun C ↦ iso_inGammaTwoZero' (isoConnectedComponent' f C) (hall _)⟩
  · right
    refine ⟨C₁.map f.symm.toHom,
      iso_inGammaTwoZero' (isoConnectedComponent' f.symm C₁).symm hC₁, fun C hne ↦ ?_⟩
    have hne' : C.map f.toHom ≠ C₁ := fun heq ↦ hne (by
      have hcomp := congrArg (ConnectedComponent.map f.symm.toHom) heq
      rwa [connectedComponent_map_symm_self'] at hcomp)
    exact iso_inGammaZero' (isoConnectedComponent' f C) (hrest _ hne')

/-- The $9$-vertex tree $T_9$ (`theorem1_5IfCounterexample`) belongs to $\Gamma^2_{\gamma(T_9)}(1)$.
-/
theorem inGammaTwo_two_one_theorem1_5IfCounterexample :
    InGammaTwo (majorCount theorem1_5IfCounterexample) 1 theorem1_5IfCounterexample := by
  rw [majorCount_theorem1_5IfCounterexample, inGammaTwo_two_iff]
  let w₂ : BalancedTreeVertex 1 ![3] ⊕ Fin 5 := .inr 2
  let G₂ := deleteVertex theorem1_5IfCounterexample w₂
  have hT : theorem1_5IfCounterexample.IsTree := theorem1_5IfCounterexample_isTree
  have hmaj : majorCount theorem1_5IfCounterexample = 2 :=
    majorCount_theorem1_5IfCounterexample
  have hw₂ : IsMajorVertex theorem1_5IfCounterexample w₂ := by
    rw [isMajorVertex_iff, degree_bridgeJoin_eq]; decide
  let emb : balancedTree 1 ![3] →g G₂ :=
    { toFun := fun v ↦ ⟨.inl v, by simp [w₂]⟩
      map_rel' := by simp [G₂, deleteVertex_adj] }
  let C₁ : G₂.ConnectedComponent := G₂.connectedComponentMk ⟨.inl k13Leaf0, by simp [w₂]⟩
  have hmem_inl : ∀ v : BalancedTreeVertex 1 ![3],
      (⟨.inl v, by simp [w₂]⟩ : {x // x ≠ w₂}) ∈ C₁ := fun v ↦
    ConnectedComponent.eq.mpr
      (((balancedTree_isTree 1 ![3]).connected.preconnected _ _).symm.map emb)
  have hclosed_inl : ∀ x y : {v : BalancedTreeVertex 1 ![3] ⊕ Fin 5 // v ≠ w₂},
      (∃ v : BalancedTreeVertex 1 ![3], x.1 = .inl v) → G₂.Adj x y →
        ∃ v : BalancedTreeVertex 1 ![3], y.1 = .inl v := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩ hadj
    rcases y with u | z
    · exact ⟨u, rfl⟩
    · dsimp only at hv
      have hadj' : theorem1_5IfCounterexample.Adj (.inl v) (.inr z) := by
        simpa [G₂, deleteVertex_adj, hv] using hadj
      rw [bridgeJoin_adj_inl_inr] at hadj'
      exact False.elim (hy (congrArg Sum.inr hadj'.2))
  let e₁ : C₁.toSimpleGraph ≃g balancedTree 1 ![3] :=
    { toFun := fun u ↦ match u.1.1 with | .inl v => v | .inr _ => k13Leaf0
      invFun := fun v ↦ ⟨⟨.inl v, by simp [w₂]⟩, hmem_inl v⟩
      left_inv := fun u ↦ by
        obtain ⟨v, hv⟩ := mem_connectedComponentMk_imp G₂ _ _ ⟨_, rfl⟩ hclosed_inl u.2
        ext; simp [hv]
      right_inv := fun _ ↦ rfl
      map_rel_iff' := @fun u v ↦ by
        obtain ⟨u', hu'⟩ := mem_connectedComponentMk_imp G₂ _ _ ⟨_, rfl⟩ hclosed_inl u.2
        obtain ⟨v', hv'⟩ := mem_connectedComponentMk_imp G₂ _ _ ⟨_, rfl⟩ hclosed_inl v.2
        simp only [Equiv.coe_fn_mk]
        rw [show C₁.toSimpleGraph.Adj u v ↔ theorem1_5IfCounterexample.Adj u.1.1 v.1.1 from
            deleteVertex_adj _ _ _ _,
          hu', hv']
        simp }
  let r0 : {v : BalancedTreeVertex 1 ![3] ⊕ Fin 5 // v ≠ w₂} := ⟨.inr 0, by simp [w₂]⟩
  let r1 : {v : BalancedTreeVertex 1 ![3] ⊕ Fin 5 // v ≠ w₂} := ⟨.inr 1, by simp [w₂]⟩
  let r3 : {v : BalancedTreeVertex 1 ![3] ⊕ Fin 5 // v ≠ w₂} := ⟨.inr 3, by simp [w₂]⟩
  let r4 : {v : BalancedTreeVertex 1 ![3] ⊕ Fin 5 // v ≠ w₂} := ⟨.inr 4, by simp [w₂]⟩
  let e01 : (G₂.connectedComponentMk r0).toSimpleGraph ≃g pathGraph 2 :=
    connectedComponentIsoPathGraphTwo G₂ r0 r1
      (by simp only [G₂, deleteVertex_adj, bridgeJoin_adj_iff]; decide)
      (by
        intro x y
        simp only [G₂, deleteVertex_adj, bridgeJoin_adj_iff, Subtype.ext_iff]
        revert x y; decide)
  let e34 : (G₂.connectedComponentMk r3).toSimpleGraph ≃g pathGraph 2 :=
    connectedComponentIsoPathGraphTwo G₂ r3 r4
      (by simp only [G₂, deleteVertex_adj, bridgeJoin_adj_iff]; decide)
      (by
        intro x y
        simp only [G₂, deleteVertex_adj, bridgeJoin_adj_iff, Subtype.ext_iff]
        revert x y; decide)
  have h01 : G₂.Adj r0 r1 := by simp only [G₂, deleteVertex_adj, bridgeJoin_adj_iff]; decide
  have h34 : G₂.Adj r3 r4 := by simp only [G₂, deleteVertex_adj, bridgeJoin_adj_iff]; decide
  have hpend01 : AttachesAtPendant theorem1_5IfCounterexample w₂ (G₂.connectedComponentMk r0) := by
    rw [attachesAtPendant_def]
    intro y hadj
    have hmem : y.1 = r0 ∨ y.1 = r1 := mem_connectedComponentMk_imp G₂ r0
      (fun z ↦ z = r0 ∨ z = r1) (Or.inl rfl)
      (by
        intro a b
        simp only [G₂, deleteVertex_adj, bridgeJoin_adj_iff, Subtype.ext_iff]
        revert a b; decide) y.2
    rcases hmem with hy0 | hy1
    · exfalso
      have hadj' : theorem1_5IfCounterexample.Adj (.inr 2) (.inr 0) := by
        simpa [w₂, r0, hy0] using hadj
      rw [bridgeJoin_adj_inr_inr, pathGraph_adj] at hadj'
      omega
    · have hne : r1 ≠ r0 := by simp [r0, r1]
      have hey : e01 y = 1 := by simp [e01, connectedComponentIsoPathGraphTwo, hy1, hne]
      rw [Iso.isPendantVertex_iff e01 y, hey, isPendantVertex_iff_degree]
      left
      decide
  have hpend34 : AttachesAtPendant theorem1_5IfCounterexample w₂ (G₂.connectedComponentMk r3) := by
    rw [attachesAtPendant_def]
    intro y hadj
    have hmem : y.1 = r3 ∨ y.1 = r4 := mem_connectedComponentMk_imp G₂ r3
      (fun z ↦ z = r3 ∨ z = r4) (Or.inl rfl)
      (by
        intro a b
        simp only [G₂, deleteVertex_adj, bridgeJoin_adj_iff, Subtype.ext_iff]
        revert a b; decide) y.2
    rcases hmem with hy3 | hy4
    · have hey : e34 y = 0 := by simp [e34, connectedComponentIsoPathGraphTwo, hy3]
      rw [Iso.isPendantVertex_iff e34 y, hey, isPendantVertex_iff_degree]
      left
      decide
    · exfalso
      have hadj' : theorem1_5IfCounterexample.Adj (.inr 2) (.inr 4) := by
        simpa [w₂, r4, hy4] using hadj
      rw [bridgeJoin_adj_inr_inr, pathGraph_adj] at hadj'
      omega
  refine ⟨hT, hmaj, w₂, hw₂, Or.inl ⟨?_, C₁, iso_inGammaTwo_one e₁ inGammaTwo_one_one_k13, ?_⟩⟩
  · intro C
    induction C using ConnectedComponent.ind with
    | h x =>
      rcases x with ⟨v | j, hx⟩
      · have hC : G₂.connectedComponentMk ⟨.inl v, hx⟩ = C₁ :=
          (C₁.mem_supp_iff _).mp (hmem_inl v)
        rw [hC, attachesAtPendant_def]
        intro y hadj
        obtain ⟨u', hu'⟩ := mem_connectedComponentMk_imp G₂ _ _ ⟨_, rfl⟩ hclosed_inl y.2
        have hadj' : theorem1_5IfCounterexample.Adj (.inr 2) (.inl u') := by
          simpa [w₂, hu'] using hadj
        rw [bridgeJoin_adj_inr_inl] at hadj'
        have hey : e₁ y = k13Leaf0 := by simp [e₁, hu', hadj'.1]
        rw [Iso.isPendantVertex_iff e₁ y, hey, isPendantVertex_iff_degree]
        left
        decide
      · have hcases : j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4 := by
          have hj2 : j ≠ 2 := fun h ↦ hx (congrArg Sum.inr h)
          fin_cases j <;> simp_all
        rcases hcases with rfl | rfl | rfl | rfl
        · exact hpend01
        · have hC : G₂.connectedComponentMk ⟨.inr 1, hx⟩ = G₂.connectedComponentMk r0 :=
            ConnectedComponent.eq.mpr h01.symm.reachable
          rwa [hC]
        · exact hpend34
        · have hC : G₂.connectedComponentMk ⟨.inr 4, hx⟩ = G₂.connectedComponentMk r3 :=
            ConnectedComponent.eq.mpr h34.symm.reachable
          rwa [hC]
  · intro C hne
    induction C using ConnectedComponent.ind with
    | h x =>
      rcases x with ⟨v | j, hx⟩
      · exact False.elim (hne ((C₁.mem_supp_iff _).mp (hmem_inl v)))
      · have hcases : j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4 := by
          have hj2 : j ≠ 2 := fun h ↦ hx (congrArg Sum.inr h)
          fin_cases j <;> simp_all
        rcases hcases with rfl | rfl | rfl | rfl
        · exact iso_inGammaZero' e01 inGammaZero_one_pathGraph_two
        · have hC : G₂.connectedComponentMk ⟨.inr 1, hx⟩ = G₂.connectedComponentMk r0 :=
            ConnectedComponent.eq.mpr h01.symm.reachable
          rw [hC]
          exact iso_inGammaZero' e01 inGammaZero_one_pathGraph_two
        · exact iso_inGammaZero' e34 inGammaZero_one_pathGraph_two
        · have hC : G₂.connectedComponentMk ⟨.inr 4, hx⟩ = G₂.connectedComponentMk r3 :=
            ConnectedComponent.eq.mpr h34.symm.reachable
          rw [hC]
          exact iso_inGammaZero' e34 inGammaZero_one_pathGraph_two

/-- The standing hypotheses of the literal "If" direction of Theorem 1.5 (`\label{1.4}`,
`p-2-0325.tex:209-215`) are jointly non-vacuous on $T_9$ (`theorem1_5IfCounterexample`) at
$\lambda = 1$. -/
theorem theorem1_5_if_standing_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (T : SimpleGraph V) (_ : DecidableRel T.Adj) (lam : ℝ),
      T.IsTree ∧ 4 ≤ pendantCount T ∧ IsEigenvalue T lam ∧
        InGammaTwo (majorCount T) lam T :=
  ⟨BalancedTreeVertex 1 ![3] ⊕ Fin 5, inferInstance, inferInstance,
    theorem1_5IfCounterexample, inferInstance, 1,
    theorem1_5IfCounterexample_isTree, by rw [pendantCount_theorem1_5IfCounterexample],
    isEigenvalue_theorem1_5IfCounterexample_one, inGammaTwo_two_one_theorem1_5IfCounterexample⟩

/-- Counterexample to the literal sufficiency (`if`) direction of Theorem 1.5 (`\label{1.4}`,
`p-2-0325.tex:209-215`): $T_9$ (`theorem1_5IfCounterexample`) is a tree with $p(T_9) = 4 \ge 4$,
eigenvalue $\lambda = 1$, and $T_9 \in \Gamma^2_{\gamma(T_9)}(1)$, yet
$m(T_9, 1) = 1 \neq 2 = p(T_9) - 2$. -/
theorem not_theorem1_5_if_witness :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (T : SimpleGraph V) (_ : DecidableRel T.Adj) (lam : ℝ),
      T.IsTree ∧ 4 ≤ pendantCount T ∧ IsEigenvalue T lam ∧
        InGammaTwo (majorCount T) lam T ∧
        T.eigenvalueMultiplicity lam ≠ pendantCount T - 2 :=
  ⟨BalancedTreeVertex 1 ![3] ⊕ Fin 5, inferInstance, inferInstance,
    theorem1_5IfCounterexample, inferInstance, 1,
    theorem1_5IfCounterexample_isTree, by rw [pendantCount_theorem1_5IfCounterexample],
    isEigenvalue_theorem1_5IfCounterexample_one, inGammaTwo_two_one_theorem1_5IfCounterexample, by
      rw [eigenvalueMultiplicity_theorem1_5IfCounterexample_one,
        pendantCount_theorem1_5IfCounterexample]
      decide⟩

/-- Disproof of the literal sufficiency (`if`) direction of Theorem 1.5 (`\label{1.4}`,
`p-2-0325.tex:209-215`). -/
theorem not_theorem1_5_if :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V]
        (T : SimpleGraph V) [DecidableRel T.Adj] (lam : ℝ),
        T.IsTree → 4 ≤ pendantCount T → IsEigenvalue T lam →
          InGammaTwo (majorCount T) lam T →
          T.eigenvalueMultiplicity lam = pendantCount T - 2) := by
  intro h
  rcases not_theorem1_5_if_witness with
    ⟨V, hfin, hdec, T, hadj, lam, hT, hp, hlam, hΓ, hne⟩
  exact hne (@h V hfin hdec T hadj lam hT hp hlam hΓ)

end Papers.arxiv_2403_17715
