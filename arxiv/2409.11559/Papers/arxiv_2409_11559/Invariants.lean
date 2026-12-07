module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11559.InvariantsM

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decorated Trees: General Additive Formulas for $\delta$ and $g - 1$

This module formalizes Notation 4.17 (`87654xvbnqctfctdvuhdiu3o9d4efwdgRSDFWe439w8d`),
Remark 4.18 (`34eDwctppCldnBpsd9iAsdtazcs2f`), and Theorem 4.19
(`90323673738bbcgcbcnpss899aaw1a`) of Cassou-Noguès and Daigle (`arXiv:2409.11559v3`) under
standard Lean axioms.

## Main declarations

* `PseudoRootedTree.subTreeArrowF`: arrow GCD invariant $F_X(\alpha)$ computed in $\mathcal{T}_X$.
* `PseudoRootedTree.corrD`, `PseudoRootedTree.corrG`: integral correction terms
  $\mathfrak{D}(\mathcal{T}, X)$ and $\mathfrak{G}(\mathcal{T}, X)$.
* `PseudoRootedTree.two_mul_corrD`, `PseudoRootedTree.two_mul_corrG`,
  `PseudoRootedTree.corrD_add_corrG`, `PseudoRootedTree.cast_corrD_rat`,
  `PseudoRootedTree.cast_corrG_rat`: integrality and rational formulas for
  $\mathfrak{D}(\mathcal{T}, X)$ and $\mathfrak{G}(\mathcal{T}, X)$.
* `PseudoRootedTree.corrD_eq_zero_of_f_eq_one`, `PseudoRootedTree.corrG_eq_zero_of_f_eq_one`:
  vanishing of the correction terms when $f(\alpha) = 1$ on $X$.
* `PseudoRootedTree.corrD_singleton`, `PseudoRootedTree.corrG_singleton`: singleton formulas.
* `PseudoRootedTree.deltaInv_eq_sum_arrowSubTree_sub_corrD_add_half_interNum`,
  `PseudoRootedTree.deltaInv_eq_sum_subTree_sub_corrD_add_interNum_partition`,
  `PseudoRootedTree.genus_sub_one_eq_sum_arrowSubTree_sub_corrG_add_half_interNum`,
  `PseudoRootedTree.genus_sub_one_eq_sum_subTree_sub_corrG_add_interNum_partition`:
  general additive formulas for $\delta(\mathcal{T})$ and $g(\mathcal{T}) - 1$.
-/

namespace Papers.arxiv_2409_11559

public section

universe u

/-- Elementary parity identity used to establish integrality of the correction terms:
for all integers $s, p, p_X$, the integer
$(s - 1)(p - p_X) - \gcd(s, p) + \gcd(s, p_X)$ is even. -/
theorem even_sub_one_mul_sub_gcd_add_gcd (s p pX : ℤ) :
    Even ((s - 1) * (p - pX) - (Int.gcd s p : ℤ) + (Int.gcd s pX : ℤ)) := by
  rw [even_iff_two_dvd, Int.dvd_iff_emod_eq_zero]
  have hdvd_gcd : ∀ x : ℤ, (2 : ℤ) ∣ (Int.gcd s x : ℤ) ↔ (2 : ℤ) ∣ s ∧ (2 : ℤ) ∣ x := fun x ↦
    ⟨fun h ↦ ⟨dvd_trans h (Int.gcd_dvd_left s x), dvd_trans h (Int.gcd_dvd_right s x)⟩,
      fun ⟨hs, hx⟩ ↦ Int.natCast_dvd_natCast.mpr
        (Nat.dvd_gcd (Int.natCast_dvd.mp hs) (Int.natCast_dvd.mp hx))⟩
  by_cases hs : (2 : ℤ) ∣ s
  · obtain ⟨k, hk⟩ := hs
    have hmod_gcd : ∀ x : ℤ, (Int.gcd s x : ℤ) % 2 = x % 2 := fun x ↦ by
      have hiff : (Int.gcd s x : ℤ) % 2 = 0 ↔ x % 2 = 0 := by
        rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero, hdvd_gcd]
        exact ⟨fun h ↦ h.2, fun hx ↦ ⟨⟨k, hk⟩, hx⟩⟩
      omega
    have hmul : (s - 1) * (p - pX) = 2 * (k * (p - pX)) - (p - pX) := by rw [hk]; ring
    have h1 := hmod_gcd p
    have h2 := hmod_gcd pX
    rw [hmul]
    omega
  · have hodd_gcd : ∀ x : ℤ, (Int.gcd s x : ℤ) % 2 = 1 := fun x ↦ by
      have hndvd : ¬(2 : ℤ) ∣ (Int.gcd s x : ℤ) := fun h ↦ hs ((hdvd_gcd x).mp h).1
      rw [Int.dvd_iff_emod_eq_zero] at hndvd
      omega
    have hs_odd : s % 2 = 1 := by rw [Int.dvd_iff_emod_eq_zero] at hs; omega
    have hmul : (s - 1) * (p - pX) = 2 * (((s - 1) / 2) * (p - pX)) := by
      have hs1 : s - 1 = 2 * ((s - 1) / 2) := by omega
      calc (s - 1) * (p - pX) = (2 * ((s - 1) / 2)) * (p - pX) := by rw [← hs1]
        _ = 2 * (((s - 1) / 2) * (p - pX)) := by ring
    have h1 := hodd_gcd p
    have h2 := hodd_gcd pX
    rw [hmul]
    omega

namespace PseudoRootedTree

variable {V A : Type u} [Fintype V] [Fintype A]

/-! ### Arrow GCD in branch subtrees and correction terms $\mathfrak{D}, \mathfrak{G}$ -/

/-- Arrow GCD invariant $F_X(\alpha)$ computed in the branch subtree $\mathcal{T}_X$. -/
noncomputable def subTreeArrowF (T : PseudoRootedTree V A) (X : Finset A)
    (hX : X ⊆ T.tree.nonZeroArrows) (α : A) (hα : α ∈ X) : ℕ :=
  (T.subTree X hX (⟨α, hα⟩ : X.Nonempty)).tree.arrowF (.inl ⟨α, hα⟩)

/-- Defining equation for `subTreeArrowF`. -/
theorem subTreeArrowF_def (T : PseudoRootedTree V A) (X : Finset A)
    (hX : X ⊆ T.tree.nonZeroArrows) (α : A) (hα : α ∈ X) :
    T.subTreeArrowF X hX α hα =
      (T.subTree X hX (⟨α, hα⟩ : X.Nonempty)).tree.arrowF (.inl ⟨α, hα⟩) := by
  rfl

/-- The global GCD invariant $F(\mathcal{T}_X)$ equals the sum of $F_X(\alpha)$ over
$\alpha \in X$. -/
theorem F_subTree_eq_sum_subTreeArrowF (T : PseudoRootedTree V A) (X : Finset A)
    (hX : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) :
    (T.subTree X hX hX_ne).tree.F =
      ∑ α ∈ X.attach, (T.subTreeArrowF X hX α.1 α.2 : ℤ) := by
  rw [DecoratedTree.F_def, T.nonZeroArrows_subTree_eq X hX hX_ne, Finset.sum_map]
  refine Finset.sum_bij (fun α _ ↦ α) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ h) (fun α _ ↦ ⟨α, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Correction term $\mathfrak{D}(\mathcal{T}, X)$ for the delta invariant $\delta$. -/
noncomputable def corrD (T : PseudoRootedTree V A) (X : Finset A)
    (hX : X ⊆ T.tree.nonZeroArrows) : ℤ :=
  (T.tree.corrM X -
    ∑ α ∈ X.attach, ((T.tree.arrowF α.1 : ℤ) - (T.subTreeArrowF X hX α.1 α.2 : ℤ))) / 2

/-- Defining equation for `corrD`. -/
theorem corrD_def (T : PseudoRootedTree V A) (X : Finset A) (hX : X ⊆ T.tree.nonZeroArrows) :
    T.corrD X hX =
      (T.tree.corrM X -
        ∑ α ∈ X.attach, ((T.tree.arrowF α.1 : ℤ) - (T.subTreeArrowF X hX α.1 α.2 : ℤ))) / 2 := by
  rfl

/-- Correction term $\mathfrak{G}(\mathcal{T}, X)$ for the genus invariant $g - 1$. -/
noncomputable def corrG (T : PseudoRootedTree V A) (X : Finset A)
    (hX : X ⊆ T.tree.nonZeroArrows) : ℤ :=
  (T.tree.corrM X +
    ∑ α ∈ X.attach, ((T.tree.arrowF α.1 : ℤ) - (T.subTreeArrowF X hX α.1 α.2 : ℤ))) / 2

/-- Defining equation for `corrG`. -/
theorem corrG_def (T : PseudoRootedTree V A) (X : Finset A) (hX : X ⊆ T.tree.nonZeroArrows) :
    T.corrG X hX =
      (T.tree.corrM X +
        ∑ α ∈ X.attach, ((T.tree.arrowF α.1 : ℤ) - (T.subTreeArrowF X hX α.1 α.2 : ℤ))) / 2 := by
  rfl

/-- The delta correction term vanishes on the empty set. -/
@[simp] theorem corrD_empty (T : PseudoRootedTree V A) :
    T.corrD ∅ (Finset.empty_subset _) = 0 := by
  simp [corrD_def]

/-- The genus correction term vanishes on the empty set. -/
@[simp] theorem corrG_empty (T : PseudoRootedTree V A) :
    T.corrG ∅ (Finset.empty_subset _) = 0 := by
  simp [corrG_def]

/-! ### Integrality, vanishing, and singleton formulas -/

/-- For $\alpha \in X \subseteq \mathcal{A} \setminus \mathcal{A}_0$, the intersection number
$I(\{\alpha\}, (\mathcal{A} \setminus \mathcal{A}_0) \setminus X)$ equals
$f(\alpha)(p(\alpha, e_\alpha) - p_X(\alpha, e_\alpha))$. -/
theorem interNum_singleton_sdiff_eq_f_mul_sub_pVal [DecidableEq A] (T : PseudoRootedTree V A)
    {X : Finset A} (hX : X ⊆ T.tree.nonZeroArrows) {α : A} (hα : α ∈ X) :
    T.tree.interNum {α} (T.tree.nonZeroArrows \ X) =
      T.tree.f α * (T.tree.pVal (.inr α) (T.tree.arrowEdge α) -
        (T.subTree X hX (⟨α, hα⟩ : X.Nonempty)).tree.pVal (.inr (.inl ⟨α, hα⟩))
          ((T.subTree X hX (⟨α, hα⟩ : X.Nonempty)).tree.arrowEdge (.inl ⟨α, hα⟩))) := by
  have hne : X.Nonempty := ⟨α, hα⟩
  have hI_split : T.tree.arrowInterNum α =
      T.tree.interNum {α} X + T.tree.interNum {α} (T.tree.nonZeroArrows \ X) := by
    rw [T.tree.arrowInterNum_eq_interNum_singleton,
      ← T.tree.interNum_union_right {α} Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hX]
  have hT := T.tree.arrowInterNum_eq_f_mul_pVal_arrowEdge α
  have hS := (T.subTree X hX hne).tree.arrowInterNum_eq_f_mul_pVal_arrowEdge (.inl ⟨α, hα⟩)
  rw [T.subTree_f_inl X hX hne ⟨α, hα⟩, T.arrowInterNum_subTree X hX hne ⟨α, hα⟩] at hS
  linarith

private theorem even_corrM_sub_sum_arrowF_sub (T : PseudoRootedTree V A) (X : Finset A)
    (hX : X ⊆ T.tree.nonZeroArrows) :
    Even (T.tree.corrM X -
      ∑ α ∈ X.attach, ((T.tree.arrowF α.1 : ℤ) - (T.subTreeArrowF X hX α.1 α.2 : ℤ))) := by
  classical
  rw [T.tree.corrM_def, ← Finset.sum_attach X, ← Finset.sum_sub_distrib, even_iff_two_dvd]
  refine Finset.dvd_sum fun α _ ↦ even_iff_two_dvd.mp ?_
  have hf_ne : T.tree.f α.1 ≠ 0 := T.tree.mem_nonZeroArrows.mp (hX α.2)
  have hI := T.interNum_singleton_sdiff_eq_f_mul_sub_pVal hX α.2
  have hne : X.Nonempty := ⟨α.1, α.2⟩
  rw [hI, Int.mul_ediv_cancel_left _ hf_ne, DecoratedTree.arrowF_def,
    subTreeArrowF_def, DecoratedTree.arrowF_def, T.subTree_f_inl X hX hne ⟨α.1, α.2⟩]
  have hev := even_sub_one_mul_sub_gcd_add_gcd (T.tree.f α.1)
    (T.tree.pVal (.inr α.1) (T.tree.arrowEdge α.1))
    ((T.subTree X hX hne).tree.pVal (.inr (.inl ⟨α.1, α.2⟩))
      ((T.subTree X hX hne).tree.arrowEdge (.inl ⟨α.1, α.2⟩)))
  convert hev using 1
  ring

/-- Twice the delta correction term equals
$\mathfrak{M}(\mathcal{T}, X) - \sum_{\alpha \in X} (F(\alpha) - F_X(\alpha))$. -/
theorem two_mul_corrD (T : PseudoRootedTree V A) (X : Finset A)
    (hX : X ⊆ T.tree.nonZeroArrows) :
    2 * T.corrD X hX =
      T.tree.corrM X -
        ∑ α ∈ X.attach, ((T.tree.arrowF α.1 : ℤ) - (T.subTreeArrowF X hX α.1 α.2 : ℤ)) := by
  obtain ⟨k, hk⟩ := T.even_corrM_sub_sum_arrowF_sub X hX
  rw [corrD_def]
  omega

/-- Twice the genus correction term equals
$\mathfrak{M}(\mathcal{T}, X) + \sum_{\alpha \in X} (F(\alpha) - F_X(\alpha))$. -/
theorem two_mul_corrG (T : PseudoRootedTree V A) (X : Finset A)
    (hX : X ⊆ T.tree.nonZeroArrows) :
    2 * T.corrG X hX =
      T.tree.corrM X +
        ∑ α ∈ X.attach, ((T.tree.arrowF α.1 : ℤ) - (T.subTreeArrowF X hX α.1 α.2 : ℤ)) := by
  obtain ⟨k, hk⟩ := T.even_corrM_sub_sum_arrowF_sub X hX
  rw [corrG_def]
  omega

/-- The sum of the delta and genus correction terms equals the multiplicity correction term:
$\mathfrak{D}(\mathcal{T}, X) + \mathfrak{G}(\mathcal{T}, X) = \mathfrak{M}(\mathcal{T}, X)$. -/
theorem corrD_add_corrG (T : PseudoRootedTree V A) (X : Finset A)
    (hX : X ⊆ T.tree.nonZeroArrows) :
    T.corrD X hX + T.corrG X hX = T.tree.corrM X := by
  have hD := T.two_mul_corrD X hX
  have hG := T.two_mul_corrG X hX
  omega

/-- Rational formula for $\mathfrak{D}(\mathcal{T}, X)$ in terms of $\mathfrak{M}(\mathcal{T}, X)$:
$\mathfrak{D}(\mathcal{T}, X) = \frac{1}{2}\mathfrak{M}(\mathcal{T}, X) -
\frac{1}{2} \sum_{\alpha \in X} (F(\alpha) - F_X(\alpha))$. -/
theorem cast_corrD_rat_eq_half (T : PseudoRootedTree V A) (X : Finset A)
    (hX : X ⊆ T.tree.nonZeroArrows) :
    (T.corrD X hX : ℚ) =
      (1 / 2 : ℚ) * (T.tree.corrM X : ℚ) -
        (1 / 2 : ℚ) * ∑ α ∈ X.attach,
          ((T.tree.arrowF α.1 : ℚ) - (T.subTreeArrowF X hX α.1 α.2 : ℚ)) := by
  have h2 : (2 : ℚ) * (T.corrD X hX : ℚ) =
      (T.tree.corrM X : ℚ) -
        ∑ α ∈ X.attach, ((T.tree.arrowF α.1 : ℚ) - (T.subTreeArrowF X hX α.1 α.2 : ℚ)) := by
    exact_mod_cast T.two_mul_corrD X hX
  linarith

/-- Rational sum formula for $\mathfrak{D}(\mathcal{T}, X)$:
$\mathfrak{D}(\mathcal{T}, X) = \sum_{\alpha \in X}
\frac{(1 - 1 / f(\alpha)) I(\{\alpha\}, X^c) - (F(\alpha) - F_X(\alpha))}{2}$. -/
theorem cast_corrD_rat [DecidableEq A] (T : PseudoRootedTree V A) (X : Finset A)
    (hX : X ⊆ T.tree.nonZeroArrows) :
    (T.corrD X hX : ℚ) =
      ∑ α ∈ X.attach,
        ((1 - (1 : ℚ) / (T.tree.f α.1 : ℚ)) *
            (T.tree.interNum {α.1} (T.tree.nonZeroArrows \ X) : ℚ) -
          ((T.tree.arrowF α.1 : ℚ) - (T.subTreeArrowF X hX α.1 α.2 : ℚ))) / 2 := by
  rw [T.cast_corrD_rat_eq_half X hX, T.tree.cast_corrM_rat hX, ← Finset.sum_attach X,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

/-- Rational formula for $\mathfrak{G}(\mathcal{T}, X)$ in terms of $\mathfrak{M}(\mathcal{T}, X)$:
$\mathfrak{G}(\mathcal{T}, X) = \frac{1}{2}\mathfrak{M}(\mathcal{T}, X) +
\frac{1}{2} \sum_{\alpha \in X} (F(\alpha) - F_X(\alpha))$. -/
theorem cast_corrG_rat_eq_half (T : PseudoRootedTree V A) (X : Finset A)
    (hX : X ⊆ T.tree.nonZeroArrows) :
    (T.corrG X hX : ℚ) =
      (1 / 2 : ℚ) * (T.tree.corrM X : ℚ) +
        (1 / 2 : ℚ) * ∑ α ∈ X.attach,
          ((T.tree.arrowF α.1 : ℚ) - (T.subTreeArrowF X hX α.1 α.2 : ℚ)) := by
  have h2 : (2 : ℚ) * (T.corrG X hX : ℚ) =
      (T.tree.corrM X : ℚ) +
        ∑ α ∈ X.attach, ((T.tree.arrowF α.1 : ℚ) - (T.subTreeArrowF X hX α.1 α.2 : ℚ)) := by
    exact_mod_cast T.two_mul_corrG X hX
  linarith

/-- Rational sum formula for $\mathfrak{G}(\mathcal{T}, X)$:
$\mathfrak{G}(\mathcal{T}, X) = \sum_{\alpha \in X}
\frac{(1 - 1 / f(\alpha)) I(\{\alpha\}, X^c) + (F(\alpha) - F_X(\alpha))}{2}$. -/
theorem cast_corrG_rat [DecidableEq A] (T : PseudoRootedTree V A) (X : Finset A)
    (hX : X ⊆ T.tree.nonZeroArrows) :
    (T.corrG X hX : ℚ) =
      ∑ α ∈ X.attach,
        ((1 - (1 : ℚ) / (T.tree.f α.1 : ℚ)) *
            (T.tree.interNum {α.1} (T.tree.nonZeroArrows \ X) : ℚ) +
          ((T.tree.arrowF α.1 : ℚ) - (T.subTreeArrowF X hX α.1 α.2 : ℚ))) / 2 := by
  rw [T.cast_corrG_rat_eq_half X hX, T.tree.cast_corrM_rat hX, ← Finset.sum_attach X,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

private theorem sum_attach_singleton {α : Type*} (a : α)
    (g : { x : α // x ∈ ({a} : Finset α) } → ℤ) :
    ∑ x ∈ ({a} : Finset α).attach, g x = g ⟨a, Finset.mem_singleton_self a⟩ := by
  rw [Finset.sum_eq_single ⟨a, Finset.mem_singleton_self a⟩]
  · intro x _ hne; exact (hne (Subtype.ext (Finset.mem_singleton.mp x.2))).elim
  · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim

private theorem sum_arrowF_sub_eq_zero_of_f_eq_one (T : PseudoRootedTree V A) {X : Finset A}
    (hX : X ⊆ T.tree.nonZeroArrows) (hf : ∀ α ∈ X, T.tree.f α = 1) :
    ∑ α ∈ X.attach, ((T.tree.arrowF α.1 : ℤ) - (T.subTreeArrowF X hX α.1 α.2 : ℤ)) = 0 := by
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hne : X.Nonempty := ⟨α.1, α.2⟩
  rw [DecoratedTree.arrowF_def, subTreeArrowF_def, DecoratedTree.arrowF_def,
    T.subTree_f_inl X hX hne ⟨α.1, α.2⟩, hf α.1 α.2]
  simp

/-- If $f(\alpha) = 1$ for all $\alpha \in X$, then $\mathfrak{D}(\mathcal{T}, X) = 0$. -/
theorem corrD_eq_zero_of_f_eq_one (T : PseudoRootedTree V A) {X : Finset A}
    (hX : X ⊆ T.tree.nonZeroArrows) (hf : ∀ α ∈ X, T.tree.f α = 1) :
    T.corrD X hX = 0 := by
  have h2 := T.two_mul_corrD X hX
  rw [T.tree.corrM_eq_zero_of_f_eq_one hf, T.sum_arrowF_sub_eq_zero_of_f_eq_one hX hf] at h2
  omega

/-- If $f(\alpha) = 1$ for all $\alpha \in X$, then $\mathfrak{G}(\mathcal{T}, X) = 0$. -/
theorem corrG_eq_zero_of_f_eq_one (T : PseudoRootedTree V A) {X : Finset A}
    (hX : X ⊆ T.tree.nonZeroArrows) (hf : ∀ α ∈ X, T.tree.f α = 1) :
    T.corrG X hX = 0 := by
  have h2 := T.two_mul_corrG X hX
  rw [T.tree.corrM_eq_zero_of_f_eq_one hf, T.sum_arrowF_sub_eq_zero_of_f_eq_one hX hf] at h2
  omega

/-- In the single-arrow subtree $\mathcal{T}_\alpha$, the arrow GCD invariant satisfies
$F_{\{\alpha\}}(\alpha) = |f(\alpha)|$. -/
theorem subTreeArrowF_singleton (T : PseudoRootedTree V A) {α : A}
    (hα : α ∈ T.tree.nonZeroArrows) :
    T.subTreeArrowF {α} (Finset.singleton_subset_iff.mpr hα) α (Finset.mem_singleton_self α) =
      (T.tree.f α).natAbs := by
  have hX : ({α} : Finset A) ⊆ T.tree.nonZeroArrows := Finset.singleton_subset_iff.mpr hα
  have hmem : α ∈ ({α} : Finset A) := Finset.mem_singleton_self α
  have hne : ({α} : Finset A).Nonempty := ⟨α, hmem⟩
  have hS := (T.subTree {α} hX hne).tree.arrowInterNum_eq_f_mul_pVal_arrowEdge (.inl ⟨α, hmem⟩)
  rw [T.subTree_f_inl {α} hX hne ⟨α, hmem⟩, T.arrowInterNum_subTree {α} hX hne ⟨α, hmem⟩,
    T.tree.interNum_singleton_self] at hS
  have hp : (T.subTree {α} hX hne).tree.pVal (.inr (.inl ⟨α, hmem⟩))
      ((T.subTree {α} hX hne).tree.arrowEdge (.inl ⟨α, hmem⟩)) = 0 := by
    have hf_ne : T.tree.f α ≠ 0 := T.tree.mem_nonZeroArrows.mp hα
    exact (mul_eq_zero.mp hS.symm).resolve_left hf_ne
  rw [subTreeArrowF_def, DecoratedTree.arrowF_def, T.subTree_f_inl {α} hX hne ⟨α, hmem⟩, hp]
  simp [Int.gcd]

/-- Twice the singleton delta correction term equals
$(f(\alpha) - 1) p(\alpha, e_\alpha) - F(\alpha) + |f(\alpha)|$. -/
theorem two_mul_corrD_singleton (T : PseudoRootedTree V A) {α : A}
    (hα : α ∈ T.tree.nonZeroArrows) :
    2 * T.corrD {α} (Finset.singleton_subset_iff.mpr hα) =
      (T.tree.f α - 1) * T.tree.pVal (.inr α) (T.tree.arrowEdge α) -
        (T.tree.arrowF α : ℤ) + |T.tree.f α| := by
  rw [T.two_mul_corrD {α} (Finset.singleton_subset_iff.mpr hα), T.tree.corrM_singleton hα,
    sum_attach_singleton, T.subTreeArrowF_singleton hα, Int.natCast_natAbs]
  ring

/-- Singleton formula for the delta correction term:
$\mathfrak{D}(\mathcal{T}, \{\alpha\}) =
\frac{(f(\alpha) - 1) p(\alpha, e_\alpha) - F(\alpha) + |f(\alpha)|}{2}$. -/
theorem corrD_singleton (T : PseudoRootedTree V A) {α : A} (hα : α ∈ T.tree.nonZeroArrows) :
    T.corrD {α} (Finset.singleton_subset_iff.mpr hα) =
      ((T.tree.f α - 1) * T.tree.pVal (.inr α) (T.tree.arrowEdge α) -
        (T.tree.arrowF α : ℤ) + |T.tree.f α|) / 2 := by
  have h2 := T.two_mul_corrD_singleton hα
  omega

/-- Rational singleton formula for $\mathfrak{D}(\mathcal{T}, \{\alpha\})$. -/
theorem cast_corrD_singleton_rat (T : PseudoRootedTree V A) {α : A}
    (hα : α ∈ T.tree.nonZeroArrows) :
    (T.corrD {α} (Finset.singleton_subset_iff.mpr hα) : ℚ) =
      (((T.tree.f α : ℚ) - 1) * (T.tree.pVal (.inr α) (T.tree.arrowEdge α) : ℚ) -
        (T.tree.arrowF α : ℚ) + |(T.tree.f α : ℚ)|) / 2 := by
  have h2 : (2 : ℚ) * (T.corrD {α} (Finset.singleton_subset_iff.mpr hα) : ℚ) =
      ((T.tree.f α : ℚ) - 1) * (T.tree.pVal (.inr α) (T.tree.arrowEdge α) : ℚ) -
        (T.tree.arrowF α : ℚ) + |(T.tree.f α : ℚ)| := by
    exact_mod_cast T.two_mul_corrD_singleton hα
  linarith

/-- Twice the singleton genus correction term equals
$(f(\alpha) - 1) p(\alpha, e_\alpha) + F(\alpha) - |f(\alpha)|$. -/
theorem two_mul_corrG_singleton (T : PseudoRootedTree V A) {α : A}
    (hα : α ∈ T.tree.nonZeroArrows) :
    2 * T.corrG {α} (Finset.singleton_subset_iff.mpr hα) =
      (T.tree.f α - 1) * T.tree.pVal (.inr α) (T.tree.arrowEdge α) +
        (T.tree.arrowF α : ℤ) - |T.tree.f α| := by
  rw [T.two_mul_corrG {α} (Finset.singleton_subset_iff.mpr hα), T.tree.corrM_singleton hα,
    sum_attach_singleton, T.subTreeArrowF_singleton hα, Int.natCast_natAbs]
  ring

/-- Singleton formula for the genus correction term:
$\mathfrak{G}(\mathcal{T}, \{\alpha\}) =
\frac{(f(\alpha) - 1) p(\alpha, e_\alpha) + F(\alpha) - |f(\alpha)|}{2}$. -/
theorem corrG_singleton (T : PseudoRootedTree V A) {α : A} (hα : α ∈ T.tree.nonZeroArrows) :
    T.corrG {α} (Finset.singleton_subset_iff.mpr hα) =
      ((T.tree.f α - 1) * T.tree.pVal (.inr α) (T.tree.arrowEdge α) +
        (T.tree.arrowF α : ℤ) - |T.tree.f α|) / 2 := by
  have h2 := T.two_mul_corrG_singleton hα
  omega

/-- Rational singleton formula for $\mathfrak{G}(\mathcal{T}, \{\alpha\})$. -/
theorem cast_corrG_singleton_rat (T : PseudoRootedTree V A) {α : A}
    (hα : α ∈ T.tree.nonZeroArrows) :
    (T.corrG {α} (Finset.singleton_subset_iff.mpr hα) : ℚ) =
      (((T.tree.f α : ℚ) - 1) * (T.tree.pVal (.inr α) (T.tree.arrowEdge α) : ℚ) +
        (T.tree.arrowF α : ℚ) - |(T.tree.f α : ℚ)|) / 2 := by
  have h2 : (2 : ℚ) * (T.corrG {α} (Finset.singleton_subset_iff.mpr hα) : ℚ) =
      ((T.tree.f α : ℚ) - 1) * (T.tree.pVal (.inr α) (T.tree.arrowEdge α) : ℚ) +
        (T.tree.arrowF α : ℚ) - |(T.tree.f α : ℚ)| := by
    exact_mod_cast T.two_mul_corrG_singleton hα
  linarith

/-! ### General additive formulas for $\delta(\mathcal{T})$ and $g(\mathcal{T}) - 1$ -/

/-- General single-arrow additive formula for $\delta(\mathcal{T})$:
$\delta(\mathcal{T}) = \sum_{\alpha \in \mathcal{A} \setminus \mathcal{A}_0}
\delta(\mathcal{T}_\alpha) - \sum_{\alpha \in \mathcal{A} \setminus \mathcal{A}_0}
\mathfrak{D}(\mathcal{T}, \{\alpha\}) +
\frac{1}{2} I(\mathcal{A} \setminus \mathcal{A}_0, \mathcal{A} \setminus \mathcal{A}_0)$. -/
theorem deltaInv_eq_sum_arrowSubTree_sub_corrD_add_half_interNum (T : PseudoRootedTree V A) :
    T.tree.deltaInv =
      ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.deltaInv -
        ∑ α ∈ T.tree.nonZeroArrows.attach,
          T.corrD {α.1} (Finset.singleton_subset_iff.mpr α.2) +
        T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows / 2 := by
  have h2d := T.tree.two_mul_deltaInv
  have hM := T.M_eq_sum_arrowSubTree_add_corrM_sub_interNum
  obtain ⟨k, hk⟩ := T.tree.even_interNum_self T.tree.nonZeroArrows
  have hhalf : 2 * (T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows / 2) =
      T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows := by omega
  have hsum_d :
      2 * ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.deltaInv =
        ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.F -
          ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.M := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ (T.arrowSubTree α.2).tree.two_mul_deltaInv
  have hsum_D :
      2 * ∑ α ∈ T.tree.nonZeroArrows.attach,
          T.corrD {α.1} (Finset.singleton_subset_iff.mpr α.2) =
        ∑ α ∈ T.tree.nonZeroArrows, T.tree.corrM {α} -
          (T.tree.F - ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.F) := by
    rw [Finset.mul_sum, DecoratedTree.F_def,
      ← Finset.sum_attach T.tree.nonZeroArrows (fun α ↦ T.tree.corrM {α}),
      ← Finset.sum_attach T.tree.nonZeroArrows (fun α ↦ (T.tree.arrowF α : ℤ)),
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [T.two_mul_corrD {α.1} (Finset.singleton_subset_iff.mpr α.2), sum_attach_singleton,
      T.arrowSubTree_def α.2,
      T.F_subTree_eq_sum_subTreeArrowF {α.1} (Finset.singleton_subset_iff.mpr α.2)
        (Finset.singleton_nonempty α.1), sum_attach_singleton]
  omega

/-- General partition additive formula for $\delta(\mathcal{T})$:
$\delta(\mathcal{T}) = \sum_{i=1}^n \delta(\mathcal{T}_{X_i}) -
\sum_{i=1}^n \mathfrak{D}(\mathcal{T}, X_i) + \sum_{i < j} I(X_i, X_j)$. -/
theorem deltaInv_eq_sum_subTree_sub_corrD_add_interNum_partition [DecidableEq A]
    (T : PseudoRootedTree V A) {n : ℕ} (X : Fin n → Finset A)
    (hX_ne : ∀ i, (X i).Nonempty)
    (hX_disj : Pairwise fun i j ↦ Disjoint (X i) (X j))
    (hX_cov : Finset.univ.biUnion X = T.tree.nonZeroArrows) :
    T.tree.deltaInv =
      ∑ i : Fin n,
          (T.subTree (X i) (fun _ h ↦ hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
            (hX_ne i)).tree.deltaInv -
        ∑ i : Fin n,
          T.corrD (X i) (fun _ h ↦ hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), T.tree.interNum (X i) (X j) := by
  have hsub : ∀ i : Fin n, X i ⊆ T.tree.nonZeroArrows := fun i _ h ↦
    hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩
  have h2d := T.tree.two_mul_deltaInv
  have hM := T.M_eq_sum_subTree_add_corrM_sub_interNum_partition_fin X hX_ne hX_disj hX_cov
  have hsum_d :
      2 * ∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.deltaInv =
        ∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.F -
          ∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.M := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (T.subTree (X i) (hsub i) (hX_ne i)).tree.two_mul_deltaInv
  have hF_part : T.tree.F = ∑ i : Fin n, ∑ α ∈ X i, (T.tree.arrowF α : ℤ) := by
    rw [DecoratedTree.F_def, ← hX_cov,
      Finset.sum_biUnion (fun _ _ _ _ hne ↦ hX_disj hne)]
  have hsum_D :
      2 * ∑ i : Fin n, T.corrD (X i) (hsub i) =
        ∑ i : Fin n, T.tree.corrM (X i) -
          (T.tree.F - ∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.F) := by
    rw [Finset.mul_sum, hF_part, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [T.two_mul_corrD (X i) (hsub i), T.F_subTree_eq_sum_subTreeArrowF (X i) (hsub i) (hX_ne i),
      ← Finset.sum_attach (X i) (fun α ↦ (T.tree.arrowF α : ℤ)), Finset.sum_sub_distrib]
  omega

/-- General single-arrow additive formula for $g(\mathcal{T}) - 1$:
$g(\mathcal{T}) - 1 = \sum_{\alpha \in \mathcal{A} \setminus \mathcal{A}_0}
(g(\mathcal{T}_\alpha) - 1) - \sum_{\alpha \in \mathcal{A} \setminus \mathcal{A}_0}
\mathfrak{G}(\mathcal{T}, \{\alpha\}) +
\frac{1}{2} I(\mathcal{A} \setminus \mathcal{A}_0, \mathcal{A} \setminus \mathcal{A}_0)$. -/
theorem genus_sub_one_eq_sum_arrowSubTree_sub_corrG_add_half_interNum (T : PseudoRootedTree V A) :
    T.tree.genus - 1 =
      ∑ α ∈ T.tree.nonZeroArrows.attach, ((T.arrowSubTree α.2).tree.genus - 1) -
        ∑ α ∈ T.tree.nonZeroArrows.attach,
          T.corrG {α.1} (Finset.singleton_subset_iff.mpr α.2) +
        T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows / 2 := by
  have h2g := T.tree.two_mul_genus
  have hM := T.M_eq_sum_arrowSubTree_add_corrM_sub_interNum
  obtain ⟨k, hk⟩ := T.tree.even_interNum_self T.tree.nonZeroArrows
  have hhalf : 2 * (T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows / 2) =
      T.tree.interNum T.tree.nonZeroArrows T.tree.nonZeroArrows := by omega
  have hsum_g :
      2 * ∑ α ∈ T.tree.nonZeroArrows.attach, ((T.arrowSubTree α.2).tree.genus - 1) =
        -∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.M -
          ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.F := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have h2 := (T.arrowSubTree α.2).tree.two_mul_genus
    omega
  have hsum_G :
      2 * ∑ α ∈ T.tree.nonZeroArrows.attach,
          T.corrG {α.1} (Finset.singleton_subset_iff.mpr α.2) =
        ∑ α ∈ T.tree.nonZeroArrows, T.tree.corrM {α} +
          (T.tree.F - ∑ α ∈ T.tree.nonZeroArrows.attach, (T.arrowSubTree α.2).tree.F) := by
    rw [Finset.mul_sum, DecoratedTree.F_def,
      ← Finset.sum_attach T.tree.nonZeroArrows (fun α ↦ T.tree.corrM {α}),
      ← Finset.sum_attach T.tree.nonZeroArrows (fun α ↦ (T.tree.arrowF α : ℤ)),
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [T.two_mul_corrG {α.1} (Finset.singleton_subset_iff.mpr α.2), sum_attach_singleton,
      T.arrowSubTree_def α.2,
      T.F_subTree_eq_sum_subTreeArrowF {α.1} (Finset.singleton_subset_iff.mpr α.2)
        (Finset.singleton_nonempty α.1), sum_attach_singleton]
  omega

/-- General partition additive formula for $g(\mathcal{T}) - 1$:
$g(\mathcal{T}) - 1 = \sum_{i=1}^n (g(\mathcal{T}_{X_i}) - 1) -
\sum_{i=1}^n \mathfrak{G}(\mathcal{T}, X_i) + \sum_{i < j} I(X_i, X_j)$. -/
theorem genus_sub_one_eq_sum_subTree_sub_corrG_add_interNum_partition [DecidableEq A]
    (T : PseudoRootedTree V A) {n : ℕ} (X : Fin n → Finset A)
    (hX_ne : ∀ i, (X i).Nonempty)
    (hX_disj : Pairwise fun i j ↦ Disjoint (X i) (X j))
    (hX_cov : Finset.univ.biUnion X = T.tree.nonZeroArrows) :
    T.tree.genus - 1 =
      ∑ i : Fin n,
          ((T.subTree (X i) (fun _ h ↦ hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
            (hX_ne i)).tree.genus - 1) -
        ∑ i : Fin n,
          T.corrG (X i) (fun _ h ↦ hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), T.tree.interNum (X i) (X j) := by
  have hsub : ∀ i : Fin n, X i ⊆ T.tree.nonZeroArrows := fun i _ h ↦
    hX_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩
  have h2g := T.tree.two_mul_genus
  have hM := T.M_eq_sum_subTree_add_corrM_sub_interNum_partition_fin X hX_ne hX_disj hX_cov
  have hsum_g :
      2 * ∑ i : Fin n, ((T.subTree (X i) (hsub i) (hX_ne i)).tree.genus - 1) =
        -∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.M -
          ∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.F := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 := (T.subTree (X i) (hsub i) (hX_ne i)).tree.two_mul_genus
    omega
  have hF_part : T.tree.F = ∑ i : Fin n, ∑ α ∈ X i, (T.tree.arrowF α : ℤ) := by
    rw [DecoratedTree.F_def, ← hX_cov,
      Finset.sum_biUnion (fun _ _ _ _ hne ↦ hX_disj hne)]
  have hsum_G :
      2 * ∑ i : Fin n, T.corrG (X i) (hsub i) =
        ∑ i : Fin n, T.tree.corrM (X i) +
          (T.tree.F - ∑ i : Fin n, (T.subTree (X i) (hsub i) (hX_ne i)).tree.F) := by
    rw [Finset.mul_sum, hF_part, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [T.two_mul_corrG (X i) (hsub i), T.F_subTree_eq_sum_subTreeArrowF (X i) (hsub i) (hX_ne i),
      ← Finset.sum_attach (X i) (fun α ↦ (T.tree.arrowF α : ℤ)), Finset.sum_sub_distrib]
  omega

end PseudoRootedTree

end

end Papers.arxiv_2409_11559
