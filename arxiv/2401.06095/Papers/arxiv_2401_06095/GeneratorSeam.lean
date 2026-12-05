module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Yi-Heng Liu, "On the Structure and
   Generators of the $n$th-order Chromatic Algebra", arXiv:2401.06095 (v1),
   https://arxiv.org/abs/2401.06095. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06095.MultiEdgeReduction

/-!
# Top-Generator Vertical Stacking and Multi-Edge Seam Identities

This module formalizes the middle-seam identities obtained when stacking a generator basis diagram
$\beta(e_{i,j}^n)$ on top of a canonical basis diagram $\beta(\pi_{\mathrm{base}})$ in Ethan
Yi-Heng Liu, *On the Structure and Generators of the $n$th-order Chromatic Algebra*
(`arXiv:2401.06095v1`), proved under standard Lean axioms.

## Main declarations

* `isEmpty_midCircle_generator_left`: stacking `betaPreDiagram (generatorPartition n i j hij)` on
  top of any planar pre-diagram produces zero middle-seam circles.
* `diagramClass_generator_mul_beta_disjoint`: multiplying a generator diagram onto a basis diagram
  whose columns in `Finset.Icc i j` are vertical strands replaces those strands by
  `generatorCentralBlock n i j`.
* `basisElem_eq_of_generator_multiEdge_seam`: unified multi-edge seam contraction-deletion formula
  expressing a split basis diagram `basisElem n (beta n π_split)` as an explicit linear combination
  of `basisElem n (beta n (generatorPartition n i j hij)) * basisElem n (beta n π_base)` and
  `basisElem n (beta n π_merged)`.

## Source correspondence

* `arXiv:2401.06095v1`, Section 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv

/-! ### 1. Sum-Permutation Orbits and Cross-Component Cycle Merging -/

private theorem sumCongr_zpow_inl {α β : Type} (σ : Perm α) (τ : Perm β) (m : ℤ) (a : α) :
    ((σ.sumCongr τ) ^ m) (Sum.inl a) = Sum.inl ((σ ^ m) a) := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one, Perm.mul_apply, ih]; rfl
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
      Perm.mul_apply, ih]
    exact (σ.sumCongr τ).injective (by simp)

private theorem sumCongr_zpow_inr {α β : Type} (σ : Perm α) (τ : Perm β) (m : ℤ) (b : β) :
    ((σ.sumCongr τ) ^ m) (Sum.inr b) = Sum.inr ((τ ^ m) b) := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one, Perm.mul_apply, ih]; rfl
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
      Perm.mul_apply, ih]
    exact (σ.sumCongr τ).injective (by simp)

private theorem sameCycle_sumCongr_inl_iff {α β : Type} (σ : Perm α) (τ : Perm β)
    (a : α) (z : α ⊕ β) :
    (σ.sumCongr τ).SameCycle (Sum.inl a) z ↔ ∃ a' : α, z = Sum.inl a' ∧ σ.SameCycle a a' := by
  rcases z with a' | b'
  · simp only [Sum.inl.injEq, exists_eq_left']
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, Sum.inl.inj ((sumCongr_zpow_inl σ τ m a).symm.trans hm)⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, (sumCongr_zpow_inl σ τ m a).trans (congrArg Sum.inl hm)⟩⟩
  · refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨_, h, _⟩ ↦ by cases h⟩
    rw [sumCongr_zpow_inl] at hm; cases hm

private theorem sameCycle_sumCongr_inr_iff {α β : Type} (σ : Perm α) (τ : Perm β)
    (b : β) (z : α ⊕ β) :
    (σ.sumCongr τ).SameCycle (Sum.inr b) z ↔ ∃ b' : β, z = Sum.inr b' ∧ τ.SameCycle b b' := by
  rcases z with a' | b'
  · refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨_, h, _⟩ ↦ by cases h⟩
    rw [sumCongr_zpow_inr] at hm; cases hm
  · simp only [Sum.inr.injEq, exists_eq_left']
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, Sum.inr.inj ((sumCongr_zpow_inr σ τ m b).symm.trans hm)⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, (sumCongr_zpow_inr σ τ m b).trans (congrArg Sum.inr hm)⟩⟩

private theorem permOrbit_sumCongr_inl {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (σ : Perm α) (τ : Perm β) (a : α) :
    (σ.sumCongr τ).permOrbit (Sum.inl a) = (σ.permOrbit a).image Sum.inl := by
  ext z
  rw [Perm.mem_permOrbit, Finset.mem_image, sameCycle_sumCongr_inl_iff]
  exact ⟨fun ⟨a', hz, hsc⟩ ↦ ⟨a', Perm.mem_permOrbit.mpr hsc, hz.symm⟩,
    fun ⟨a', ha', hz⟩ ↦ ⟨a', hz.symm, Perm.mem_permOrbit.mp ha'⟩⟩

private theorem permOrbit_sumCongr_inr {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (σ : Perm α) (τ : Perm β) (b : β) :
    (σ.sumCongr τ).permOrbit (Sum.inr b) = (τ.permOrbit b).image Sum.inr := by
  ext z
  rw [Perm.mem_permOrbit, Finset.mem_image, sameCycle_sumCongr_inr_iff]
  exact ⟨fun ⟨b', hz, hsc⟩ ↦ ⟨b', Perm.mem_permOrbit.mpr hsc, hz.symm⟩,
    fun ⟨b', hb', hz⟩ ↦ ⟨b', hz.symm, Perm.mem_permOrbit.mp hb'⟩⟩

private theorem sameCycle_swap_inl_inr_mul_sumCongr {α β : Type} [Finite α] [DecidableEq α]
    [Finite β] [DecidableEq β] (σ : Perm α) (τ : Perm β) (a₀ : α) (b₀ : β) :
    let ρ : Perm (α ⊕ β) := Equiv.swap (Sum.inl a₀) (Sum.inr b₀) * (σ.sumCongr τ)
    (∀ a : α, σ.SameCycle a₀ a → ρ.SameCycle (Sum.inl a₀) (Sum.inl a)) ∧
      (∀ b : β, τ.SameCycle b₀ b → ρ.SameCycle (Sum.inl a₀) (Sum.inr b)) ∧
      (∀ z : α ⊕ β, ρ.SameCycle (Sum.inl a₀) z →
        (∃ a, z = Sum.inl a ∧ σ.SameCycle a₀ a) ∨ (∃ b, z = Sum.inr b ∧ τ.SameCycle b₀ b)) ∧
      (∀ a : α, ¬ σ.SameCycle a₀ a → ∀ z : α ⊕ β,
        ρ.SameCycle (Sum.inl a) z ↔ ∃ a', z = Sum.inl a' ∧ σ.SameCycle a a') ∧
      (∀ b : β, ¬ τ.SameCycle b₀ b → ∀ z : α ⊕ β,
        ρ.SameCycle (Sum.inr b) z ↔ ∃ b', z = Sum.inr b' ∧ τ.SameCycle b b') := by
  intro ρ
  have hpow_fix : ∀ {γ : Type} (π : Perm γ) (x : γ) {r : ℕ}, (π ^ r) x = x →
      ∀ q : ℕ, (π ^ (r * q)) x = x := by
    intro _ π x r hr q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hr, ih]
  let rA := σ.firstReturnTime (· = a₀) ⟨a₀, rfl⟩
  have hrA_pos : 1 ≤ rA := σ.one_le_firstReturnTime (· = a₀) ⟨a₀, rfl⟩
  have hrA_eq : (σ ^ rA) a₀ = a₀ := σ.pow_firstReturnTime_apply_prop (· = a₀) ⟨a₀, rfl⟩
  have hρ_pow_a₀ : ∀ k : ℕ, k < rA → (ρ ^ k) (Sum.inl a₀) = Sum.inl ((σ ^ k) a₀) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk1 : k + 1 < rA := hk
      have hne : (σ ^ (k + 1)) a₀ ≠ a₀ :=
        σ.not_prop_pow_apply_of_lt_firstReturnTime (· = a₀) ⟨a₀, rfl⟩ (by omega) hk1
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      dsimp only [ρ]
      have hstep : σ ((σ ^ k) a₀) = (σ ^ (k + 1)) a₀ := by rw [pow_succ', Perm.mul_apply]
      rw [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl, hstep,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne (Sum.inl.inj h)) (by simp)]
  have hsc_ab : ρ.SameCycle (Sum.inl a₀) (Sum.inr b₀) := ⟨(rA : ℕ), by
    change (ρ ^ rA) (Sum.inl a₀) = Sum.inr b₀
    rw [← Nat.sub_add_cancel hrA_pos, pow_succ', Perm.mul_apply, hρ_pow_a₀ (rA - 1) (by omega)]
    dsimp only [ρ]
    have hstep : σ ((σ ^ (rA - 1)) a₀) = a₀ := by
      rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hrA_pos, hrA_eq]
    rw [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl, hstep, Equiv.swap_apply_left]⟩
  have hsc_a : ∀ a : α, σ.SameCycle a₀ a → ρ.SameCycle (Sum.inl a₀) (Sum.inl a) := fun a ha ↦ by
    obtain ⟨m, rfl⟩ := ha.exists_nat_pow_eq
    have hmod_eq : (σ ^ m) a₀ = (σ ^ (m % rA)) a₀ := by
      conv_lhs => rw [← Nat.div_add_mod m rA, add_comm, pow_add, Perm.mul_apply,
        hpow_fix σ a₀ hrA_eq (m / rA)]
    rw [hmod_eq]
    exact ⟨(m % rA : ℕ), hρ_pow_a₀ (m % rA) (Nat.mod_lt m hrA_pos)⟩
  let rB := τ.firstReturnTime (· = b₀) ⟨b₀, rfl⟩
  have hrB_pos : 1 ≤ rB := τ.one_le_firstReturnTime (· = b₀) ⟨b₀, rfl⟩
  have hrB_eq : (τ ^ rB) b₀ = b₀ := τ.pow_firstReturnTime_apply_prop (· = b₀) ⟨b₀, rfl⟩
  have hρ_pow_b₀ : ∀ k : ℕ, k < rB → (ρ ^ k) (Sum.inr b₀) = Sum.inr ((τ ^ k) b₀) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hne : (τ ^ (k + 1)) b₀ ≠ b₀ :=
        τ.not_prop_pow_apply_of_lt_firstReturnTime (· = b₀) ⟨b₀, rfl⟩ (by omega) hk
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      dsimp only [ρ]
      have hstep : τ ((τ ^ k) b₀) = (τ ^ (k + 1)) b₀ := by rw [pow_succ', Perm.mul_apply]
      rw [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr, hstep,
        Equiv.swap_apply_of_ne_of_ne (by simp) (fun h ↦ hne (Sum.inr.inj h))]
  have hsc_b : ∀ b : β, τ.SameCycle b₀ b → ρ.SameCycle (Sum.inl a₀) (Sum.inr b) := fun b hb ↦ by
    refine hsc_ab.trans ?_
    obtain ⟨m, rfl⟩ := hb.exists_nat_pow_eq
    have hmod_eq : (τ ^ m) b₀ = (τ ^ (m % rB)) b₀ := by
      conv_lhs => rw [← Nat.div_add_mod m rB, add_comm, pow_add, Perm.mul_apply,
        hpow_fix τ b₀ hrB_eq (m / rB)]
    rw [hmod_eq]
    exact ⟨(m % rB : ℕ), hρ_pow_b₀ (m % rB) (Nat.mod_lt m hrB_pos)⟩
  have hinv_cancel : ∀ {γ : Type} (π : Perm γ) (y : γ), π (π⁻¹ y) = y := fun _ _ ↦ by simp
  have hout_inl : ∀ a : α, ¬ σ.SameCycle a₀ a → ∀ m : ℤ,
      (ρ ^ m) (Sum.inl a) = Sum.inl ((σ ^ m) a) := fun a hna m ↦ by
    induction m using Int.induction_on with
    | zero => rfl
    | succ m ih =>
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one, Perm.mul_apply, ih]
      have hne : σ ((σ ^ (m : ℤ)) a) ≠ a₀ := fun h ↦
        hna (Perm.SameCycle.symm ⟨(m : ℤ) + 1, by
          rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, h]⟩)
      dsimp only [ρ]
      rw [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne (Sum.inl.inj h)) (by simp)]
      rfl
    | pred m ih =>
      rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
        Perm.mul_apply, Perm.mul_apply, ih]
      apply ρ.injective
      rw [hinv_cancel ρ]
      have hne : σ (σ⁻¹ ((σ ^ (-m : ℤ)) a)) ≠ a₀ := by
        rw [hinv_cancel σ]
        exact fun h ↦ hna (Perm.SameCycle.symm ⟨(-m : ℤ), h⟩)
      dsimp only [ρ]
      rw [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne (Sum.inl.inj h)) (by simp),
        hinv_cancel σ]
  have hout_inr : ∀ b : β, ¬ τ.SameCycle b₀ b → ∀ m : ℤ,
      (ρ ^ m) (Sum.inr b) = Sum.inr ((τ ^ m) b) := fun b hnb m ↦ by
    induction m using Int.induction_on with
    | zero => rfl
    | succ m ih =>
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one, Perm.mul_apply, ih]
      have hne : τ ((τ ^ (m : ℤ)) b) ≠ b₀ := fun h ↦
        hnb (Perm.SameCycle.symm ⟨(m : ℤ) + 1, by
          rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, h]⟩)
      dsimp only [ρ]
      rw [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr,
        Equiv.swap_apply_of_ne_of_ne (by simp) (fun h ↦ hne (Sum.inr.inj h))]
      rfl
    | pred m ih =>
      rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
        Perm.mul_apply, Perm.mul_apply, ih]
      apply ρ.injective
      rw [hinv_cancel ρ]
      have hne : τ (τ⁻¹ ((τ ^ (-m : ℤ)) b)) ≠ b₀ := by
        rw [hinv_cancel τ]
        exact fun h ↦ hnb (Perm.SameCycle.symm ⟨(-m : ℤ), h⟩)
      dsimp only [ρ]
      rw [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr,
        Equiv.swap_apply_of_ne_of_ne (by simp) (fun h ↦ hne (Sum.inr.inj h)),
        hinv_cancel τ]
  have hiff_inl : ∀ a : α, ¬ σ.SameCycle a₀ a → ∀ z : α ⊕ β,
      ρ.SameCycle (Sum.inl a) z ↔ ∃ a', z = Sum.inl a' ∧ σ.SameCycle a a' := fun a hna z ↦ by
    rcases z with a' | b'
    · simp only [Sum.inl.injEq, exists_eq_left']
      exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, Sum.inl.inj ((hout_inl a hna m).symm.trans hm)⟩,
        fun ⟨m, hm⟩ ↦ ⟨m, (hout_inl a hna m).trans (congrArg Sum.inl hm)⟩⟩
    · refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨_, h, _⟩ ↦ by cases h⟩
      rw [hout_inl a hna m] at hm; cases hm
  have hiff_inr : ∀ b : β, ¬ τ.SameCycle b₀ b → ∀ z : α ⊕ β,
      ρ.SameCycle (Sum.inr b) z ↔ ∃ b', z = Sum.inr b' ∧ τ.SameCycle b b' := fun b hnb z ↦ by
    rcases z with a' | b'
    · refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨_, h, _⟩ ↦ by cases h⟩
      rw [hout_inr b hnb m] at hm; cases hm
    · simp only [Sum.inr.injEq, exists_eq_left']
      exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, Sum.inr.inj ((hout_inr b hnb m).symm.trans hm)⟩,
        fun ⟨m, hm⟩ ↦ ⟨m, (hout_inr b hnb m).trans (congrArg Sum.inr hm)⟩⟩
  refine ⟨hsc_a, hsc_b, fun z hz ↦ ?_, hiff_inl, hiff_inr⟩
  rcases z with a | b
  · by_cases ha : σ.SameCycle a₀ a
    · exact Or.inl ⟨a, rfl, ha⟩
    · obtain ⟨a', ha'_eq, hsc'⟩ := (hiff_inl a ha (Sum.inl a₀)).mp hz.symm
      exact absurd hsc'.symm (Sum.inl.inj ha'_eq ▸ ha)
  · by_cases hb : τ.SameCycle b₀ b
    · exact Or.inr ⟨b, rfl, hb⟩
    · obtain ⟨b', hb'_eq, _⟩ := (hiff_inr b hb (Sum.inl a₀)).mp hz.symm
      cases hb'_eq

/-! ### 2. Generator Pre-Diagram Helpers and Middle-Circle Vanishing -/

private theorem part_generatorPartition_of_mem {n : ℕ} {i j : Fin n} (hij : i < j)
    {k : Fin (2 * n)} (hk : k ∈ generatorCentralBlock n i j) :
    (generatorPartition n i j hij).1.1.part k = generatorCentralBlock n i j :=
  (generatorPartition n i j hij).1.1.part_eq_of_mem
    (by rw [parts_generatorPartition]; exact Finset.mem_insert_self _ _) hk

private theorem part_generatorPartition_of_notMem {n : ℕ} {i j s : Fin n} (hij : i < j)
    (hs : s ∉ Finset.Icc i j) :
    (generatorPartition n i j hij).1.1.part (bottomPt n s) = {bottomPt n s, topPt n s} ∧
      (generatorPartition n i j hij).1.1.part (topPt n s) = {bottomPt n s, topPt n s} := by
  have hmem : ({bottomPt n s, topPt n s} : Finset (Fin (2 * n))) ∈
      (generatorPartition n i j hij).1.1.parts := by
    rw [parts_generatorPartition]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩, rfl⟩)
  exact ⟨(generatorPartition n i j hij).1.1.part_eq_of_mem hmem (by simp),
    (generatorPartition n i j hij).1.1.part_eq_of_mem hmem (by simp)⟩

private theorem mem_generatorBetaD_iff {n : ℕ} {i j : Fin n} (hij : i < j) (k : Fin (2 * n)) :
    3 ≤ ((generatorPartition n i j hij).1.1.part k).card ↔
      k ∈ generatorCentralBlock n i j := by
  refine ⟨fun hk3 ↦ ?_, fun hkc ↦ ?_⟩
  · by_contra hnot
    obtain ⟨s | s, hs_eq⟩ := (boundarySideEquiv n).surjective k
    · rw [boundarySideEquiv_inl] at hs_eq
      have hs_not : s ∉ Finset.Icc i j :=
        fun hs ↦ hnot (hs_eq ▸ (bottomPt_mem_generatorCentralBlock_iff n i j s).mpr hs)
      rw [← hs_eq, (part_generatorPartition_of_notMem hij hs_not).1,
        Finset.card_pair (bottomPt_ne_topPt n s s)] at hk3
      omega
    · rw [boundarySideEquiv_inr] at hs_eq
      have hs_not : s ∉ Finset.Icc i j :=
        fun hs ↦ hnot (hs_eq ▸ (topPt_mem_generatorCentralBlock_iff n i j s).mpr hs)
      rw [← hs_eq, (part_generatorPartition_of_notMem hij hs_not).2,
        Finset.card_pair (bottomPt_ne_topPt n s s)] at hk3
      omega
  · rw [part_generatorPartition_of_mem hij hkc]
    have := four_le_card_generatorCentralBlock hij; omega

private theorem betaEdgeRev_strand_of_part_eq {n : ℕ}
    (π : SingletonFreeNoncrossingPartition (2 * n)) {a b : Fin (2 * n)} (hab : a ≠ b)
    (hpart : π.1.1.part a = {a, b}) :
    (betaPreDiagram π).edgeRev (Sum.inl a) = Sum.inl b := by
  have hc2 : (π.1.1.part a).card = 2 := by rw [hpart, Finset.card_pair hab]
  have hrev : (betaPreDiagram π).edgeRev (Sum.inl a) = Sum.inl (π.1.1.formPerm a) := by
    change betaEdgeRevFun π (Sum.inl a) = _; rw [betaEdgeRevFun_inl]
    exact dite_eq_right_of_eq_false (eq_false (by omega))
  have hm : π.1.1.formPerm a ∈ ({a, b} : Finset (Fin (2 * n))) :=
    hpart ▸ π.1.1.formPerm_apply_mem_part (Finset.mem_univ a)
  have hne : π.1.1.formPerm a ≠ a := fun h ↦ by
    have := π.1.1.formPerm_apply_eq_self_iff.mp h; omega
  have hfb : π.1.1.formPerm a = b :=
    (Finset.mem_insert.mp hm).elim (fun h ↦ absurd h hne) Finset.mem_singleton.mp
  exact hrev.trans (congrArg Sum.inl hfb)

private theorem generatorBeta_edgeRev_outside {n : ℕ} {i j s : Fin n} (hij : i < j)
    (hs : s ∉ Finset.Icc i j) :
    (betaPreDiagram (generatorPartition n i j hij)).edgeRev (Sum.inl (bottomPt n s)) =
        Sum.inl (topPt n s) ∧
      (betaPreDiagram (generatorPartition n i j hij)).edgeRev (Sum.inl (topPt n s)) =
        Sum.inl (bottomPt n s) := by
  obtain ⟨hp_b, hp_t⟩ := part_generatorPartition_of_notMem hij hs
  exact ⟨betaEdgeRev_strand_of_part_eq _ (bottomPt_ne_topPt n s s) hp_b,
    betaEdgeRev_strand_of_part_eq _ (topPt_ne_bottomPt n s s)
      (hp_t.trans (Finset.pair_comm _ _))⟩

/-- Stacking `betaPreDiagram (generatorPartition n i j hij)` on top of any pre-diagram `B` never
creates middle-seam circles (`IsEmpty (MidCircle _ B)`). -/
theorem isEmpty_midCircle_generator_left {n : ℕ} (i j : Fin n) (hij : i < j) (B : PreDiagram n) :
    IsEmpty (MidCircle (betaPreDiagram (generatorPartition n i j hij)) B) := by
  let E := betaPreDiagram (generatorPartition n i j hij)
  have hbot : ∀ s : Fin n, ReachesExtOrInner E B (Sum.inl (Sum.inl (bottomPt n s))) := fun s ↦ by
    have hce := (midRibbonGraph E B).componentOf_edgeRev (Sum.inl (Sum.inl (bottomPt n s)))
    by_cases hs : s ∈ Finset.Icc i j
    · have hc3 : 3 ≤ ((generatorPartition n i j hij).1.1.part (bottomPt n s)).card :=
        (mem_generatorBetaD_iff hij _).mpr ((bottomPt_mem_generatorCentralBlock_iff n i j s).mpr hs)
      have hrev : E.edgeRev (Sum.inl (bottomPt n s)) = Sum.inr ⟨bottomPt n s, hc3⟩ := by
        change betaEdgeRev (generatorPartition n i j hij) (Sum.inl (bottomPt n s)) = _
        rw [betaEdgeRev_apply, betaEdgeRevFun_inl]
        exact dite_eq_left_of_eq_true (eq_true hc3)
      exact (reachesExtOrInner_iff E B _).mpr ⟨Sum.inl (Sum.inr ⟨bottomPt n s, hc3⟩), trivial,
        ((congrArg (midRibbonGraph E B).componentOf (congrArg Sum.inl hrev)).symm.trans hce).symm⟩
    · have hrev := (generatorBeta_edgeRev_outside hij hs).1
      exact (reachesExtOrInner_iff E B _).mpr ⟨Sum.inl (Sum.inl (topPt n s)), le_topPt n s,
        ((congrArg (midRibbonGraph E B).componentOf (congrArg Sum.inl hrev)).symm.trans hce).symm⟩
  have hall : ∀ z : StackDart n E B, ReachesExtOrInner E B z := fun z ↦ by
    by_cases hz : IsExtOrInner z
    · exact reachesExtOrInner_of_isExtOrInner hz
    · rcases z with (k | _) | (k | _)
      · have hk : k.val < n := Nat.lt_of_not_le hz
        have hkeq : k = bottomPt n ⟨k.val, hk⟩ := by ext; simp
        rw [hkeq]; exact hbot _
      · exact absurd trivial hz
      · have hk : n ≤ k.val := Nat.le_of_not_lt hz
        let s : Fin n := ⟨2 * n - 1 - k.val, by omega⟩
        have hkeq : k = topPt n s := by ext; simp [s]; omega
        rw [hkeq]
        have hrot := midRibbonGraph_rot_of_not_isExtOrInner E B
          (x := Sum.inr (Sum.inl (topPt n s))) (by simp; have := le_topPt n s; omega)
        rw [midSwap_inr_topPt] at hrot
        exact (reachesExtOrInner_rot_iff E B _).mp (hrot ▸ hbot s)
      · exact absurd trivial hz
  exact ⟨Quotient.ind fun x ↦ (x.2 (hall x.1)).elim⟩

private theorem isEmpty_vcomp_circles_generator_left {n : ℕ} (i j : Fin n) (hij : i < j)
    (π_base : SingletonFreeNoncrossingPartition (2 * n)) :
    IsEmpty ((betaPreDiagram (generatorPartition n i j hij)).vcomp
      (betaPreDiagram π_base)).circles := by
  let h1 : IsEmpty (betaPreDiagram (generatorPartition n i j hij)).circles :=
    inferInstanceAs (IsEmpty PEmpty)
  let h2 : IsEmpty (betaPreDiagram π_base).circles := inferInstanceAs (IsEmpty PEmpty)
  let h3 : IsEmpty (MidCircle (betaPreDiagram (generatorPartition n i j hij))
      (betaPreDiagram π_base)) :=
    isEmpty_midCircle_generator_left i j hij (betaPreDiagram π_base)
  exact @instIsEmptySum _ _ (@instIsEmptySum _ _ h1 h2) h3

private theorem vcompEdgeRev_eq_of_steps {n : ℕ} {A B : PreDiagram n}
    {w₁ w₂ : Fin (2 * n) ⊕ (A.D ⊕ B.D)} {r : ℕ} (hr0 : 0 < r)
    (hpow : ((stackStep A B) ^ r) (extOrInnerEquiv.symm w₁).1 = (extOrInnerEquiv.symm w₂).1)
    (hmin : ∀ t, 0 < t → t < r → ¬ IsExtOrInner (((stackStep A B) ^ t)
      (extOrInnerEquiv.symm w₁).1)) :
    vcompEdgeRev A B w₁ = w₂ := by
  rw [vcompEdgeRev_def, Equiv.permCongr_apply]
  have hsub : (stackStep A B).firstReturn IsExtOrInner (extOrInnerEquiv.symm w₁) =
      extOrInnerEquiv.symm w₂ := Subtype.ext <| by
    rw [Perm.coe_firstReturn_apply,
      ((stackStep A B).firstReturnTime_eq_iff IsExtOrInner (extOrInnerEquiv.symm w₁)).mpr
        ⟨hr0, hpow.symm ▸ (extOrInnerEquiv.symm w₂).2, hmin⟩, hpow]
  rw [hsub, Equiv.apply_symm_apply]

private theorem vcompEdgeRev_outside_pair {n : ℕ} {i j : Fin n} (hij : i < j) (B : PreDiagram n)
    {k k' : Fin (2 * n)} (hB_rev : B.edgeRev (Sum.inl k) = Sum.inl k')
    (hk_top : ∀ s ∈ Finset.Icc i j, k ≠ topPt n s)
    (hk'_top : ∀ s ∈ Finset.Icc i j, k' ≠ topPt n s) :
    vcompEdgeRev (betaPreDiagram (generatorPartition n i j hij)) B (Sum.inl k) = Sum.inl k' := by
  let E := betaPreDiagram (generatorPartition n i j hij)
  obtain ⟨s | s, hs_eq⟩ := (boundarySideEquiv n).surjective k
  · rw [boundarySideEquiv_inl] at hs_eq
    have hk_lt : k.val < n := hs_eq ▸ bottomPt_lt n s
    obtain ⟨t | t, ht_eq⟩ := (boundarySideEquiv n).surjective k'
    · rw [boundarySideEquiv_inl] at ht_eq
      have hk'_lt : k'.val < n := ht_eq ▸ bottomPt_lt n t
      refine vcompEdgeRev_eq_of_steps (A := E) (B := B) (r := 1) (by omega) ?_ (by omega)
      rw [pow_one, extOrInnerEquiv_symm_inl_of_lt hk_lt, extOrInnerEquiv_symm_inl_of_lt hk'_lt,
        stackStep_def, Perm.mul_apply, (@midSwap_eq_self_iff n E B (Sum.inr (Sum.inl k))).mpr hk_lt]
      exact congrArg Sum.inr hB_rev
    · rw [boundarySideEquiv_inr] at ht_eq
      have ht_not : t ∉ Finset.Icc i j := fun ht ↦ hk'_top t ht ht_eq.symm
      have hk'_le : n ≤ k'.val := ht_eq ▸ le_topPt n t
      refine vcompEdgeRev_eq_of_steps (A := E) (B := B) (r := 2) (by omega) ?_ ?_
      · rw [extOrInnerEquiv_symm_inl_of_lt hk_lt, extOrInnerEquiv_symm_inl_of_le hk'_le,
          pow_two, Perm.mul_apply]
        have hs1 : stackStep E B (Sum.inr (Sum.inl k)) = Sum.inr (Sum.inl (topPt n t)) := by
          rw [stackStep_def, Perm.mul_apply,
            (@midSwap_eq_self_iff n E B (Sum.inr (Sum.inl k))).mpr hk_lt]
          exact congrArg Sum.inr (hB_rev.trans (congrArg Sum.inl ht_eq.symm))
        rw [hs1, stackStep_def, Perm.mul_apply, midSwap_inr_topPt]
        exact congrArg Sum.inl ((generatorBeta_edgeRev_outside hij ht_not).1.trans
          (congrArg Sum.inl ht_eq))
      · intro r hr0 hr2; obtain rfl : r = 1 := by omega
        rw [pow_one, extOrInnerEquiv_symm_inl_of_lt hk_lt, stackStep_def, Perm.mul_apply,
          (@midSwap_eq_self_iff n E B (Sum.inr (Sum.inl k))).mpr hk_lt]
        change ¬ IsExtOrInner (Sum.inr (B.edgeRev (Sum.inl k)))
        rw [hB_rev, isExtOrInner_inr_inl_iff]; omega
  · rw [boundarySideEquiv_inr] at hs_eq
    have hs_not : s ∉ Finset.Icc i j := fun hs ↦ hk_top s hs hs_eq.symm
    have hk_le : n ≤ k.val := hs_eq ▸ le_topPt n s
    obtain ⟨t | t, ht_eq⟩ := (boundarySideEquiv n).surjective k'
    · rw [boundarySideEquiv_inl] at ht_eq
      have hk'_lt : k'.val < n := ht_eq ▸ bottomPt_lt n t
      refine vcompEdgeRev_eq_of_steps (A := E) (B := B) (r := 2) (by omega) ?_ ?_
      · rw [extOrInnerEquiv_symm_inl_of_le hk_le, extOrInnerEquiv_symm_inl_of_lt hk'_lt,
          pow_two, Perm.mul_apply]
        have hs1 : stackStep E B (Sum.inl (Sum.inl k)) = Sum.inl (Sum.inl (bottomPt n s)) := by
          rw [stackStep_def, Perm.mul_apply,
            (@midSwap_eq_self_iff n E B (Sum.inl (Sum.inl k))).mpr hk_le, ← hs_eq]
          exact congrArg Sum.inl (generatorBeta_edgeRev_outside hij hs_not).2
        rw [hs1, stackStep_def, Perm.mul_apply, midSwap_inl_bottomPt, hs_eq]
        exact congrArg Sum.inr hB_rev
      · intro r hr0 hr2; obtain rfl : r = 1 := by omega
        rw [pow_one, extOrInnerEquiv_symm_inl_of_le hk_le, stackStep_def, Perm.mul_apply,
          (@midSwap_eq_self_iff n E B (Sum.inl (Sum.inl k))).mpr hk_le, ← hs_eq]
        change ¬ IsExtOrInner (Sum.inl (E.edgeRev (Sum.inl (topPt n s))))
        rw [(generatorBeta_edgeRev_outside hij hs_not).2, isExtOrInner_inl_inl_iff]
        have := bottomPt_lt n s; omega
    · rw [boundarySideEquiv_inr] at ht_eq
      have ht_not : t ∉ Finset.Icc i j := fun ht ↦ hk'_top t ht ht_eq.symm
      have hk'_le : n ≤ k'.val := ht_eq ▸ le_topPt n t
      have hs1 : stackStep E B (Sum.inl (Sum.inl k)) = Sum.inl (Sum.inl (bottomPt n s)) := by
        rw [stackStep_def, Perm.mul_apply,
          (@midSwap_eq_self_iff n E B (Sum.inl (Sum.inl k))).mpr hk_le, ← hs_eq]
        exact congrArg Sum.inl (generatorBeta_edgeRev_outside hij hs_not).2
      have hs2 : stackStep E B (Sum.inl (Sum.inl (bottomPt n s))) =
          Sum.inr (Sum.inl (topPt n t)) := by
        rw [stackStep_def, Perm.mul_apply, midSwap_inl_bottomPt, hs_eq]
        exact congrArg Sum.inr (hB_rev.trans (congrArg Sum.inl ht_eq.symm))
      refine vcompEdgeRev_eq_of_steps (A := E) (B := B) (r := 3) (by omega) ?_ ?_
      · rw [extOrInnerEquiv_symm_inl_of_le hk_le, extOrInnerEquiv_symm_inl_of_le hk'_le,
          show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_two, pow_one, Perm.mul_apply,
          Perm.mul_apply, hs1, hs2, stackStep_def, Perm.mul_apply, midSwap_inr_topPt]
        exact congrArg Sum.inl ((generatorBeta_edgeRev_outside hij ht_not).1.trans
          (congrArg Sum.inl ht_eq))
      · intro r hr0 hr3
        obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
        · rw [pow_one, extOrInnerEquiv_symm_inl_of_le hk_le, hs1, isExtOrInner_inl_inl_iff]
          have := bottomPt_lt n s; omega
        · rw [pow_two, Perm.mul_apply, extOrInnerEquiv_symm_inl_of_le hk_le, hs1, hs2,
            isExtOrInner_inr_inl_iff]
          have := le_topPt n t; omega

private theorem vcompEdgeRev_inr_inr_beta {n : ℕ} {i j : Fin n} (hij : i < j)
    (π_base : SingletonFreeNoncrossingPartition (2 * n))
    (dB : (betaPreDiagram π_base).D) (hd_top : ∀ s ∈ Finset.Icc i j, dB.1 ≠ topPt n s) :
    vcompEdgeRev (betaPreDiagram (generatorPartition n i j hij)) (betaPreDiagram π_base)
      (Sum.inr (Sum.inr dB)) = Sum.inl dB.1 := by
  let E := betaPreDiagram (generatorPartition n i j hij)
  let B := betaPreDiagram π_base
  obtain ⟨s | s, hs_eq⟩ := (boundarySideEquiv n).surjective dB.1
  · rw [boundarySideEquiv_inl] at hs_eq
    have hd_lt : dB.1.val < n := hs_eq ▸ bottomPt_lt n s
    refine vcompEdgeRev_eq_of_steps (A := E) (B := B) (r := 1) (by omega) ?_ (by omega)
    rw [pow_one, extOrInnerEquiv_symm_inr_inr, extOrInnerEquiv_symm_inl_of_lt hd_lt,
      stackStep_def, Perm.mul_apply, (midSwap_eq_self_iff (Sum.inr (Sum.inr dB))).mpr trivial]
    rfl
  · rw [boundarySideEquiv_inr] at hs_eq
    have hs_not : s ∉ Finset.Icc i j := fun hs ↦ hd_top s hs hs_eq.symm
    have hd_le : n ≤ dB.1.val := hs_eq ▸ le_topPt n s
    refine vcompEdgeRev_eq_of_steps (A := E) (B := B) (r := 2) (by omega) ?_ ?_
    · rw [extOrInnerEquiv_symm_inr_inr, extOrInnerEquiv_symm_inl_of_le hd_le, pow_two,
        Perm.mul_apply]
      have hs1 : stackStep E B (Sum.inr (Sum.inr dB)) = Sum.inr (Sum.inl (topPt n s)) := by
        rw [stackStep_def, Perm.mul_apply, (midSwap_eq_self_iff (Sum.inr (Sum.inr dB))).mpr trivial]
        exact congrArg Sum.inr (congrArg Sum.inl hs_eq.symm)
      rw [hs1, stackStep_def, Perm.mul_apply, midSwap_inr_topPt]
      exact congrArg Sum.inl ((generatorBeta_edgeRev_outside hij hs_not).1.trans
        (congrArg Sum.inl hs_eq))
    · intro r hr0 hr2; obtain rfl : r = 1 := by omega
      rw [pow_one, extOrInnerEquiv_symm_inr_inr, stackStep_def, Perm.mul_apply,
        (midSwap_eq_self_iff (Sum.inr (Sum.inr dB))).mpr trivial]
      change ¬ IsExtOrInner (Sum.inr (Sum.inl dB.1))
      rw [isExtOrInner_inr_inl_iff]; omega

private theorem vcompEdgeRev_inr_inl_generator_top {n : ℕ} {i j s : Fin n} (hij : i < j)
    (B : PreDiagram n)
    (dE : (betaPreDiagram (generatorPartition n i j hij)).D) (hd_eq : dE.1 = topPt n s) :
    vcompEdgeRev (betaPreDiagram (generatorPartition n i j hij)) B (Sum.inr (Sum.inl dE)) =
      Sum.inl dE.1 := by
  have hd_le : n ≤ dE.1.val := hd_eq ▸ le_topPt n s
  refine vcompEdgeRev_eq_of_steps (r := 1) (by omega) ?_ (by omega)
  rw [pow_one, extOrInnerEquiv_symm_inr_inl, extOrInnerEquiv_symm_inl_of_le hd_le,
    stackStep_def, Perm.mul_apply, (midSwap_eq_self_iff (Sum.inl (Sum.inr dE))).mpr trivial]
  rfl

private theorem vcompEdgeRev_inr_inl_generator_bottom_strand {n : ℕ} {i j s : Fin n} (hij : i < j)
    (B : PreDiagram n)
    (dE : (betaPreDiagram (generatorPartition n i j hij)).D) (hd_eq : dE.1 = bottomPt n s)
    (hB_strand : B.edgeRev (Sum.inl (topPt n s)) = Sum.inl (bottomPt n s)) :
    vcompEdgeRev (betaPreDiagram (generatorPartition n i j hij)) B (Sum.inr (Sum.inl dE)) =
      Sum.inl dE.1 := by
  let E := betaPreDiagram (generatorPartition n i j hij)
  have hd_lt : dE.1.val < n := hd_eq ▸ bottomPt_lt n s
  refine vcompEdgeRev_eq_of_steps (A := E) (B := B) (r := 2) (by omega) ?_ ?_
  · rw [extOrInnerEquiv_symm_inr_inl, extOrInnerEquiv_symm_inl_of_lt hd_lt, pow_two, Perm.mul_apply]
    have hs1 : stackStep E B (Sum.inl (Sum.inr dE)) = Sum.inl (Sum.inl (bottomPt n s)) := by
      rw [stackStep_def, Perm.mul_apply, (midSwap_eq_self_iff (Sum.inl (Sum.inr dE))).mpr trivial]
      exact congrArg Sum.inl (congrArg Sum.inl hd_eq)
    rw [hs1, stackStep_def, Perm.mul_apply, midSwap_inl_bottomPt]
    exact congrArg Sum.inr (hB_strand.trans (congrArg Sum.inl hd_eq.symm))
  · intro r hr0 hr2; obtain rfl : r = 1 := by omega
    rw [pow_one, extOrInnerEquiv_symm_inr_inl, stackStep_def, Perm.mul_apply,
      (midSwap_eq_self_iff (Sum.inl (Sum.inr dE))).mpr trivial]
    change ¬ IsExtOrInner (Sum.inl (Sum.inl dE.1))
    rw [isExtOrInner_inl_inl_iff]; omega

/-! ### 3. Disjoint-Seam Stacking Identity -/

/-- Disjoint-seam stacking identity: if `π_base` has vertical strands `{bottomPt n s, topPt n s}`
on every column `s ∈ Finset.Icc i j` (`i < j`), and `π` replaces those `j - i + 1` vertical
strands by `generatorCentralBlock n i j`, then multiplying
`basisElem n (beta n (generatorPartition n i j hij))` on the left of `basisElem n (beta n π_base)`
yields `basisElem n (beta n π)`. -/
theorem diagramClass_generator_mul_beta_disjoint {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) (hij : i < j)
    (π_base π : SingletonFreeNoncrossingPartition (2 * n))
    (hstrands : ∀ s ∈ Finset.Icc i j,
      π_base.1.1.part (topPt n s) = {bottomPt n s, topPt n s})
    (hparts : π.1.1.parts = insert (generatorCentralBlock n i j)
      (π_base.1.1.parts \ (Finset.Icc i j).image
        (fun s ↦ ({bottomPt n s, topPt n s} : Finset (Fin (2 * n)))))) :
    basisElem n (beta n (generatorPartition n i j hij)) * basisElem n (beta n π_base) =
      basisElem n (beta n π) := by
  let πG := generatorPartition n i j hij
  let E := betaPreDiagram πG
  let B := betaPreDiagram π_base
  have hbE : (beta n πG).1 = ChromaticDiagram.mk E := congrArg Subtype.val (beta_def n πG)
  have hbB : (beta n π_base).1 = ChromaticDiagram.mk B := congrArg Subtype.val (beta_def n π_base)
  rw [basisElem_apply, basisElem_apply, hbE, hbB, ← diagramClass_mul, ChromaticDiagram.mk_mul_mk]
  have hB_strand_top : ∀ s ∈ Finset.Icc i j,
      B.edgeRev (Sum.inl (topPt n s)) = Sum.inl (bottomPt n s) := fun s hs ↦
    betaEdgeRev_strand_of_part_eq π_base (topPt_ne_bottomPt n s s)
      ((hstrands s hs).trans (Finset.pair_comm _ _))
  have hBD_outside : ∀ (d : B.D), ∀ s ∈ Finset.Icc i j, d.1 ≠ topPt n s := fun d s hs ht ↦ by
    have hc := d.2
    rw [ht, hstrands s hs, Finset.card_pair (bottomPt_ne_topPt n s s)] at hc; omega
  let bdry : E.D ⊕ B.D → Fin (2 * n) := Sum.elim Subtype.val Subtype.val
  have hbdry : ∀ d : E.D ⊕ B.D, vcompEdgeRev E B (Sum.inr d) = Sum.inl (bdry d) := by
    rintro (dE | dB)
    · have hdE_mem := (mem_generatorBetaD_iff hij dE.1).mp dE.2
      rw [generatorCentralBlock_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
        at hdE_mem
      rcases hdE_mem with ⟨s, hs, hbot⟩ | ⟨s, _, htop⟩
      · exact vcompEdgeRev_inr_inl_generator_bottom_strand hij B dE hbot.symm (hB_strand_top s hs)
      · exact vcompEdgeRev_inr_inl_generator_top hij B dE htop.symm
    · exact vcompEdgeRev_inr_inr_beta hij π_base dB (hBD_outside dB)
  have hno : ∀ d : (E.vcomp B).D, ¬ (E.vcomp B).IsInnerDart d := fun d hd ↦ by
    obtain ⟨d', hd'⟩ := ((E.vcomp B).isInnerDart_iff d).mp hd
    have hb := hbdry d
    change (E.vcomp B).edgeRev (Sum.inr d) = Sum.inl (bdry d) at hb
    rw [hb] at hd'; cases hd'
  have hdeg : ∀ d : (E.vcomp B).D, 2 ≤ ((E.vcomp B).rot.permOrbit d).card := fun d ↦ by
    let d' : E.D ⊕ B.D := d
    change 2 ≤ ((E.rot.sumCongr B.rot).permOrbit d').card
    rcases d' with dE | dB
    · rw [permOrbit_sumCongr_inl, Finset.card_image_of_injective _ Sum.inl_injective]
      exact le_trans (by decide) (((PreDiagram.isBasisPreDiagram_iff _).mp
        (isBasisPreDiagram_betaPreDiagram πG)).2.2.2 dE)
    · rw [permOrbit_sumCongr_inr, Finset.card_image_of_injective _ Sum.inr_injective]
      exact le_trans (by decide) (((PreDiagram.isBasisPreDiagram_iff _).mp
        (isBasisPreDiagram_betaPreDiagram π_base)).2.2.2 dB)
  refine diagramClass_eq_beta_of_noInner_two_le hn (E.vcomp B) π hno
    (isEmpty_vcomp_circles_generator_left i j hij π_base) hdeg ?_
  apply Finpartition.ext_of_part; intro k _
  by_cases hk_cen : k ∈ generatorCentralBlock n i j
  · have hc3 : 3 ≤ (πG.1.1.part k).card := (mem_generatorBetaD_iff hij k).mpr hk_cen
    let dE : E.D := ⟨k, hc3⟩
    have hp := part_boundaryPartition_of_outerDarts (E.vcomp B) bdry hbdry (Sum.inl dE)
    have horb : ((E.vcomp B).rot.permOrbit (Sum.inl dE)).image bdry =
        (E.rot.permOrbit dE).image Subtype.val := by
      change ((E.rot.sumCongr B.rot).permOrbit (Sum.inl dE)).image bdry = _
      rw [permOrbit_sumCongr_inl, Finset.image_image]; rfl
    exact hp.trans (horb.trans ((image_permOrbit_betaPreDiagram πG dE).trans
      ((part_generatorPartition_of_mem hij hk_cen).trans
        (π.1.1.part_eq_of_mem (hparts ▸ Finset.mem_insert_self _ _) hk_cen).symm)))
  · have hk_base_mem : π_base.1.1.part k ∈ π.1.1.parts := by
      rw [hparts]
      refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
        ⟨π_base.1.1.part_mem.mpr (Finset.mem_univ k), fun himg ↦ ?_⟩)
      obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp himg
      have hk_in : k ∈ ({bottomPt n s, topPt n s} : Finset _) :=
        hseq ▸ π_base.1.1.mem_part_self.mpr (Finset.mem_univ k)
      rcases Finset.mem_insert.mp hk_in with rfl | hk_top
      · exact hk_cen ((bottomPt_mem_generatorCentralBlock_iff n i j s).mpr hs)
      · rw [Finset.mem_singleton.mp hk_top] at hk_cen
        exact hk_cen ((topPt_mem_generatorCentralBlock_iff n i j s).mpr hs)
    have hπ_part : π.1.1.part k = π_base.1.1.part k :=
      π.1.1.part_eq_of_mem hk_base_mem (π_base.1.1.mem_part_self.mpr (Finset.mem_univ k))
    rw [hπ_part]
    by_cases hk3 : 3 ≤ (π_base.1.1.part k).card
    · let dB : B.D := ⟨k, hk3⟩
      have hp := part_boundaryPartition_of_outerDarts (E.vcomp B) bdry hbdry (Sum.inr dB)
      have horb : ((E.vcomp B).rot.permOrbit (Sum.inr dB)).image bdry =
          (B.rot.permOrbit dB).image Subtype.val := by
        change ((E.rot.sumCongr B.rot).permOrbit (Sum.inr dB)).image bdry = _
        rw [permOrbit_sumCongr_inr, Finset.image_image]; rfl
      exact hp.trans (horb.trans (image_permOrbit_betaPreDiagram π_base dB))
    · have hge2 := π_base.two_le_card (π_base.1.1.part_mem.mpr (Finset.mem_univ k))
      have hcard2 : (π_base.1.1.part k).card = 2 := by omega
      let k' := π_base.1.1.formPerm k
      have hk'_mem : k' ∈ π_base.1.1.part k :=
        π_base.1.1.formPerm_apply_mem_part (Finset.mem_univ k)
      have hk'_ne : k' ≠ k := fun h ↦ by
        have := π_base.1.1.formPerm_apply_eq_self_iff.mp h; omega
      have hpair : π_base.1.1.part k = {k, k'} := (Finset.eq_of_subset_of_card_le
        (fun x hx ↦ (Finset.mem_insert.mp hx).elim
          (fun h ↦ h.symm ▸ π_base.1.1.mem_part_self.mpr (Finset.mem_univ k))
          (fun h ↦ Finset.mem_singleton.mp h ▸ hk'_mem))
        (by rw [hcard2, Finset.card_pair hk'_ne.symm])).symm
      have hk'_not_top : ∀ s ∈ Finset.Icc i j, k' ≠ topPt n s := fun s hs ht' ↦ by
        have heq : π_base.1.1.part k = {bottomPt n s, topPt n s} :=
          ((π_base.1.1.mem_part_iff_part_eq_part (Finset.mem_univ k')
            (Finset.mem_univ k)).mp hk'_mem).symm.trans (ht' ▸ hstrands s hs)
        have hkin : k ∈ ({bottomPt n s, topPt n s} : Finset _) :=
          heq ▸ π_base.1.1.mem_part_self.mpr (Finset.mem_univ k)
        rcases Finset.mem_insert.mp hkin with rfl | hkt
        · exact hk_cen ((bottomPt_mem_generatorCentralBlock_iff n i j s).mpr hs)
        · rw [Finset.mem_singleton.mp hkt] at hk_cen
          exact hk_cen ((topPt_mem_generatorCentralBlock_iff n i j s).mpr hs)
      have hB_rev : B.edgeRev (Sum.inl k) = Sum.inl k' :=
        betaEdgeRev_strand_of_part_eq π_base hk'_ne.symm hpair
      have hH_rev : (E.vcomp B).edgeRev (Sum.inl k) = Sum.inl k' :=
        vcompEdgeRev_outside_pair hij B hB_rev
          (fun s hs hk_eq ↦ hk_cen (hk_eq ▸ (topPt_mem_generatorCentralBlock_iff n i j s).mpr hs))
          hk'_not_top
      exact (part_eq_pair_of_edgeRev_inl (E.vcomp B) hH_rev).2.1.trans hpair.symm

/-! ### 4. Unified Multi-Edge Seam Contraction-Deletion Identity -/

private theorem finRotate_two_mul_val {n : ℕ} (hn : 1 ≤ n) (k : Fin (2 * n))
    (hk : k.val + 1 < 2 * n) : (finRotate (2 * n) k).val = k.val + 1 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  change (finRotate (2 * n' + 1).succ k).val = k.val + 1
  rw [coe_finRotate, ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ by
    have hv := congrArg Fin.val h
    change k.val = 2 * n' + 1 at hv; omega)]

/-- Unified multi-edge seam contraction-deletion identity: stacking
`beta n (generatorPartition n i j hij)` on top of `beta n π_base` creates a
`(j.val - p.val + 1)`-fold parallel inner multi-edge between the central generator vertex and the
`M ∪ (Finset.Icc p j).image (topPt n)` vertex of `π_base`, whose contraction gives
`basisElem n (beta n π_merged)` and whose deletion gives `basisElem n (beta n π_split)`. -/
theorem basisElem_eq_of_generator_multiEdge_seam {n : ℕ} (hn : 1 ≤ n)
    (i p j : Fin n) (hij : i < j) (hip : i ≤ p) (hpj : p ≤ j)
    (π_split π_merged π_base : SingletonFreeNoncrossingPartition (2 * n))
    {L M : Finset (Fin (2 * n))}
    (hLp : L ∈ π_split.1.1.parts) (hMp : M ∈ π_split.1.1.parts) (hML : M ≠ L)
    (hL_eq : L = (Finset.Icc i j).image (topPt n) ∪ (Finset.Ico i p).image (bottomPt n))
    (hmerged : π_merged.1.1.parts = insert (L ∪ M) ((π_split.1.1.parts.erase L).erase M))
    (hbase : π_base.1.1.parts =
      insert (M ∪ (Finset.Icc p j).image (topPt n)) ((π_split.1.1.parts.erase L).erase M) ∪
        (Finset.Ico i p).image (fun r ↦ ({bottomPt n r, topPt n r} : Finset (Fin (2 * n))))) :
    basisElem n (beta n π_split) =
      (-1 : ChromaticField) ^ (j.val - p.val + 1) •
        (basisElem n (beta n (generatorPartition n i j hij)) * basisElem n (beta n π_base) -
          multiEdgeCoeff (j.val - p.val + 1) • basisElem n (beta n π_merged)) := by
  let πG := generatorPartition n i j hij
  let E := betaPreDiagram πG
  let B := betaPreDiagram π_base
  let T_multi := (Finset.Icc p j).image (topPt n)
  let rest := (π_split.1.1.parts.erase L).erase M
  have hT_sub_L : T_multi ⊆ L := fun x hx ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    rw [hL_eq]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_Icc.mpr ⟨hip.trans (Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2⟩))
  have hdisj_ML : Disjoint M L := π_split.1.1.disjoint hMp hLp hML
  have hdisj_MT : Disjoint M T_multi := hdisj_ML.mono_right hT_sub_L
  have hM_card2 : 2 ≤ M.card := π_split.two_le_card hMp
  have hL_card2 : 2 ≤ L.card := π_split.two_le_card hLp
  have hp_mem_T : topPt n p ∈ T_multi :=
    Finset.mem_image_of_mem _ (Finset.left_mem_Icc.mpr hpj)
  have hMT_card3 : 3 ≤ (M ∪ T_multi).card := by
    rw [Finset.card_union_of_disjoint hdisj_MT]
    have hT_pos : 1 ≤ T_multi.card := Finset.card_pos.mpr ⟨topPt n p, hp_mem_T⟩
    omega
  have hMT_mem_base : M ∪ T_multi ∈ π_base.1.1.parts := by
    rw [hbase]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hpart_MT : ∀ x ∈ M ∪ T_multi, π_base.1.1.part x = M ∪ T_multi :=
    fun x hx ↦ π_base.1.1.part_eq_of_mem hMT_mem_base hx
  have hB_strand_Ico : ∀ s ∈ Finset.Ico i p,
      π_base.1.1.part (topPt n s) = {bottomPt n s, topPt n s} := fun s hs ↦
    π_base.1.1.part_eq_of_mem
      (by rw [hbase]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)) (by simp)
  let m : ℕ := j.val - p.val
  have hm_eq : m + 1 = j.val - p.val + 1 := rfl
  let col : Fin (m + 1) → Fin n := fun r ↦
    ⟨p.val + r.val, by have := j.isLt; have := r.isLt; have : p.val ≤ j.val := hpj; omega⟩
  have hcol_inj : Function.Injective col := fun r₁ r₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [col] at hv; exact Fin.ext (by omega)
  have hcol_Icc_pj : ∀ r : Fin (m + 1), col r ∈ Finset.Icc p j := fun r ↦ by
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; dsimp only [col]
    have := r.isLt; have : p.val ≤ j.val := hpj; omega
  have hcol_Icc_ij : ∀ r : Fin (m + 1), col r ∈ Finset.Icc i j := fun r ↦
    Finset.mem_Icc.mpr ⟨hip.trans (Finset.mem_Icc.mp (hcol_Icc_pj r)).1,
      (Finset.mem_Icc.mp (hcol_Icc_pj r)).2⟩
  let uE : Fin (m + 1) → E.D := fun r ↦
    ⟨bottomPt n (col r), (mem_generatorBetaD_iff hij _).mpr
      ((bottomPt_mem_generatorCentralBlock_iff n i j _).mpr (hcol_Icc_ij r))⟩
  let vB : Fin (m + 1) → B.D := fun r ↦
    ⟨topPt n (col r), by
      rw [hpart_MT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hcol_Icc_pj r)))]
      exact hMT_card3⟩
  let u : Fin (m + 1) ↪ (E.vcomp B).D :=
    ⟨fun r ↦ Sum.inl (uE r),
     fun r₁ r₂ h ↦ hcol_inj (bottomPt_injective n (congrArg Subtype.val (Sum.inl.inj h)))⟩
  let v : Fin (m + 1) ↪ (E.vcomp B).D :=
    ⟨fun r ↦ Sum.inr (vB r),
     fun r₁ r₂ h ↦ hcol_inj (topPt_injective n (congrArg Subtype.val (Sum.inr.inj h)))⟩
  have huv : ∀ r₁ r₂, u r₁ ≠ v r₂ := fun _ _ h ↦ by cases h
  have hrev_uv : ∀ r : Fin (m + 1), (E.vcomp B).edgeRev (Sum.inr (u r)) = Sum.inr (v r) :=
    fun r ↦ by
      refine vcompEdgeRev_eq_of_steps (A := E) (B := B) (r := 2) (by omega) ?_ ?_
      · change (stackStep E B ^ 2) (extOrInnerEquiv.symm (Sum.inr (Sum.inl (uE r)))).1 =
            (extOrInnerEquiv.symm (Sum.inr (Sum.inr (vB r)))).1
        rw [extOrInnerEquiv_symm_inr_inl, extOrInnerEquiv_symm_inr_inr, pow_two, Perm.mul_apply]
        have hs1 : stackStep E B (Sum.inl (Sum.inr (uE r))) =
            Sum.inl (Sum.inl (bottomPt n (col r))) := by
          rw [stackStep_def, Perm.mul_apply,
            (midSwap_eq_self_iff (Sum.inl (Sum.inr (uE r)))).mpr trivial]; rfl
        rw [hs1, stackStep_def, Perm.mul_apply, midSwap_inl_bottomPt]
        change Sum.inr (B.edgeRev (Sum.inl (topPt n (col r)))) = Sum.inr (Sum.inr (vB r))
        congr 1
        change betaEdgeRev π_base (Sum.inl (topPt n (col r))) = Sum.inr (vB r)
        rw [betaEdgeRev_apply, betaEdgeRevFun_inl]
        exact dite_eq_left_of_eq_true (eq_true (vB r).2)
      · intro t ht0 ht2; obtain rfl : t = 1 := by omega
        change ¬ IsExtOrInner ((stackStep E B ^ 1)
          (extOrInnerEquiv.symm (Sum.inr (Sum.inl (uE r)))).1)
        rw [pow_one, extOrInnerEquiv_symm_inr_inl, stackStep_def, Perm.mul_apply,
          (midSwap_eq_self_iff (Sum.inl (Sum.inr (uE r)))).mpr trivial]
        change ¬ IsExtOrInner (Sum.inl (Sum.inl (bottomPt n (col r))))
        rw [isExtOrInner_inl_inl_iff]; have := bottomPt_lt n (col r); omega
  have hrot_u : ∀ r : Fin m, (E.vcomp B).rot (u r.castSucc) = u r.succ := fun r ↦ by
    apply congrArg Sum.inl; apply Subtype.ext
    change ((finRotate (2 * n)).firstReturn (· ∈ πG.1.1.part (uE r.castSucc).1)
      ⟨(uE r.castSucc).1, πG.1.1.mem_part_self.mpr (Finset.mem_univ _)⟩).1 = (uE r.succ).1
    have hstep : finRotate (2 * n) (uE r.castSucc).1 = (uE r.succ).1 := by
      apply Fin.ext
      rw [finRotate_two_mul_val hn]
      · dsimp only [uE, col]; simp; omega
      · have := (col r.castSucc).isLt; dsimp only [uE, col]; simp; omega
    have hmem : (uE r.succ).1 ∈ πG.1.1.part (uE r.castSucc).1 := by
      rw [part_generatorPartition_of_mem hij
        ((bottomPt_mem_generatorCentralBlock_iff n i j _).mpr (hcol_Icc_ij r.castSucc))]
      exact (bottomPt_mem_generatorCentralBlock_iff n i j _).mpr (hcol_Icc_ij r.succ)
    exact (congrArg Subtype.val ((finRotate (2 * n)).firstReturn_apply_of_apply
      (· ∈ πG.1.1.part (uE r.castSucc).1) (hstep.symm ▸ hmem))).trans hstep
  have hrot_v : ∀ r : Fin m, (E.vcomp B).rot (v r.succ) = v r.castSucc := fun r ↦ by
    apply congrArg Sum.inr; apply Subtype.ext
    change ((finRotate (2 * n)).firstReturn (· ∈ π_base.1.1.part (vB r.succ).1)
      ⟨(vB r.succ).1, π_base.1.1.mem_part_self.mpr (Finset.mem_univ _)⟩).1 = (vB r.castSucc).1
    have hstep : finRotate (2 * n) (vB r.succ).1 = (vB r.castSucc).1 := by
      apply Fin.ext
      have hcol_lt := (col r.succ).isLt
      rw [finRotate_two_mul_val hn]
      · dsimp only [vB, col] at hcol_lt ⊢; simp; omega
      · dsimp only [vB, col] at hcol_lt ⊢; simp; omega
    have hmem : (vB r.castSucc).1 ∈ π_base.1.1.part (vB r.succ).1 := by
      rw [hpart_MT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hcol_Icc_pj r.succ)))]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hcol_Icc_pj r.castSucc))
    exact (congrArg Subtype.val ((finRotate (2 * n)).firstReturn_apply_of_apply
      (· ∈ π_base.1.1.part (vB r.succ).1) (hstep.symm ▸ hmem))).trans hstep
  have hnl_uv : ¬ (E.vcomp B).rot.SameCycle (u 0) (v 0) := fun hsc ↦ by
    obtain ⟨_, h, _⟩ := (sameCycle_sumCongr_inl_iff E.rot B.rot (uE 0) (Sum.inr (vB 0))).mp hsc
    cases h
  have hdel_formula := diagramClass_deleteMultiEdge hn (E.vcomp B) u v huv hrev_uv hrot_u hrot_v
    hnl_uv
  have hbE : (beta n πG).1 = ChromaticDiagram.mk E := congrArg Subtype.val (beta_def n πG)
  have hbB : (beta n π_base).1 = ChromaticDiagram.mk B := congrArg Subtype.val (beta_def n π_base)
  have hprod : diagramClass n (ChromaticDiagram.mk (E.vcomp B)) =
      basisElem n (beta n πG) * basisElem n (beta n π_base) := by
    rw [basisElem_apply, basisElem_apply, hbE, hbB, ← diagramClass_mul, ChromaticDiagram.mk_mul_mk]
  -- Characterize surviving darts in `E.D` and `B.D`
  have hkeep_inl_iff : ∀ dE : E.D,
      keepMultiDart u v (Sum.inl dE) ↔ dE.1 ∈ L := fun dE ↦ by
    have hdE_cen := (mem_generatorBetaD_iff hij dE.1).mp dE.2
    refine (keepMultiDart_iff u v (Sum.inl dE : (E.vcomp B).D)).trans
      ((and_iff_left (fun r h ↦ by cases h)).trans ⟨fun hnu ↦ ?_, fun hLmem r h ↦ ?_⟩)
    · rw [generatorCentralBlock_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
        at hdE_cen
      rw [hL_eq, Finset.mem_union]
      rcases hdE_cen with ⟨s, hs, hbot⟩ | ⟨s, hs, htop⟩
      · by_cases hsp : s < p
        · exact Or.inr (Finset.mem_image.mpr
            ⟨s, Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hs).1, hsp⟩, hbot⟩)
        · exfalso
          have hps : p.val ≤ s.val := not_lt.mp hsp
          have hsj : s.val ≤ j.val := (Finset.mem_Icc.mp hs).2
          let r : Fin (m + 1) := ⟨s.val - p.val, by omega⟩
          have hcr : col r = s := Fin.ext (by dsimp only [col, r]; omega)
          exact hnu r (congrArg Sum.inl (Subtype.ext (hbot.symm.trans (by simp [uE, hcr]))))
      · exact Or.inl (Finset.mem_image.mpr ⟨s, hs, htop⟩)
    · have heq : dE.1 = bottomPt n (col r) := congrArg Subtype.val (Sum.inl.inj h)
      rw [heq, hL_eq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hLmem
      rcases hLmem with ⟨s, _, hs⟩ | ⟨s, hs, hs_eq⟩
      · exact topPt_ne_bottomPt n s (col r) hs
      · have hsc : s = col r := bottomPt_injective n hs_eq
        have hlt : (col r).val < p.val := hsc ▸ (Finset.mem_Ico.mp hs).2
        dsimp only [col] at hlt; omega
  have hkeep_inr_iff : ∀ dB : B.D,
      keepMultiDart u v (Sum.inr dB) ↔ dB.1 ∉ T_multi := fun dB ↦ by
    refine (keepMultiDart_iff u v (Sum.inr dB : (E.vcomp B).D)).trans
      ((and_iff_right (fun r h ↦ by cases h)).trans ⟨fun hnv hT ↦ ?_, fun hnT r h ↦ hnT ?_⟩)
    · obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.mp hT
      have hps : p.val ≤ s.val := (Finset.mem_Icc.mp hs).1
      have hsj : s.val ≤ j.val := (Finset.mem_Icc.mp hs).2
      let r : Fin (m + 1) := ⟨s.val - p.val, by omega⟩
      have hcr : col r = s := Fin.ext (by dsimp only [col, r]; omega)
      exact hnv r (congrArg Sum.inr (Subtype.ext (hs_eq.symm.trans (by simp [vB, hcr]))))
    · have heq : dB.1 = topPt n (col r) := congrArg Subtype.val (Sum.inr.inj h)
      exact heq ▸ Finset.mem_image_of_mem _ (hcol_Icc_pj r)
  have hdB_not_L : ∀ dB : B.D, keepMultiDart u v (Sum.inr dB) → dB.1 ∉ L := fun dB hk hLmem ↦ by
    have hnT := (hkeep_inr_iff dB).mp hk
    have hpB := π_base.1.1.part_mem.mpr (Finset.mem_univ dB.1)
    rw [hbase, Finset.mem_union, Finset.mem_insert, Finset.mem_image] at hpB
    rcases hpB with (hp_MT | hp_rest) | ⟨s, hs, hp_str⟩
    · have hin : dB.1 ∈ M ∪ T_multi := hp_MT ▸ π_base.1.1.mem_part_self.mpr (Finset.mem_univ _)
      rcases Finset.mem_union.mp hin with hinM | hinT
      · exact Finset.disjoint_left.mp hdisj_ML hinM hLmem
      · exact hnT hinT
    · have hQr := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_rest)
      have hQL : π_base.1.1.part dB.1 ≠ L :=
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp_rest)).1
      exact hQL (π_split.1.1.disjoint.elim hQr hLp
        (Finset.not_disjoint_iff.mpr ⟨dB.1, π_base.1.1.mem_part_self.mpr (Finset.mem_univ _),
          hLmem⟩))
    · have hc := dB.2
      rw [← hp_str, Finset.card_pair (bottomPt_ne_topPt n s s)] at hc; omega
  let K := keepMultiDart u v
  let H_del := (E.vcomp B).deleteMultiEdge u v hrev_uv
  let H_con := (E.vcomp B).contractMultiEdge u v hrev_uv
  let bdryS : {x : (E.vcomp B).D // K x} → Fin (2 * n) :=
    fun z ↦ Sum.elim Subtype.val Subtype.val z.1
  have hbdryS_rev : ∀ z : {x : (E.vcomp B).D // K x},
      restrictInnerEdgeRev (E.vcomp B) K
        (keepAugOf_keepMultiDart_edgeRev_iff (E.vcomp B) u v hrev_uv) (Sum.inr z) =
        Sum.inl (bdryS z) := fun z ↦ by
    have hinj : Function.Injective
        (Sum.map (@id (Fin (2 * n)))
          (Subtype.val : {x : (E.vcomp B).D // K x} → (E.vcomp B).D)) :=
      Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
    apply hinj
    refine (restrictInnerEdgeRev_val (E.vcomp B) K
      (keepAugOf_keepMultiDart_edgeRev_iff (E.vcomp B) u v hrev_uv) (Sum.inr z)).trans ?_
    change vcompEdgeRev E B (Sum.inr z.1) = Sum.inl (bdryS z)
    rcases hz : (z.1 : E.D ⊕ B.D) with dE | dB
    · have hbd : bdryS z = dE.1 := by dsimp only [bdryS]; rw [hz]; rfl
      rw [hbd]
      have hLmem : dE.1 ∈ L := (hkeep_inl_iff dE).mp (hz ▸ z.2)
      rw [hL_eq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hLmem
      rcases hLmem with ⟨s, _, htop⟩ | ⟨s, hs, hbot⟩
      · exact vcompEdgeRev_inr_inl_generator_top hij B dE htop.symm
      · exact vcompEdgeRev_inr_inl_generator_bottom_strand hij B dE hbot.symm
          (betaEdgeRev_strand_of_part_eq π_base (topPt_ne_bottomPt n s s)
            ((hB_strand_Ico s hs).trans (Finset.pair_comm _ _)))
    · have hbd : bdryS z = dB.1 := by dsimp only [bdryS]; rw [hz]; rfl
      rw [hbd]
      have hnL : dB.1 ∉ L := hdB_not_L dB (hz ▸ z.2)
      exact vcompEdgeRev_inr_inr_beta hij π_base dB fun s hs ht ↦
        hnL (ht ▸ (hL_eq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)))
  let bdryDel : H_del.D → Fin (2 * n) := bdryS
  let bdryCon : H_con.D → Fin (2 * n) := bdryS
  have hbdryDel_rev : ∀ z : H_del.D, H_del.edgeRev (Sum.inr z) = Sum.inl (bdryDel z) := hbdryS_rev
  have hbdryCon_rev : ∀ z : H_con.D, H_con.edgeRev (Sum.inr z) = Sum.inl (bdryCon z) := hbdryS_rev
  have hno_del : ∀ z : H_del.D, ¬ H_del.IsInnerDart z := fun z hz ↦ by
    obtain ⟨w, hw⟩ := (H_del.isInnerDart_iff z).mp hz
    rw [hbdryDel_rev z] at hw; cases hw
  have hno_con : ∀ z : H_con.D, ¬ H_con.IsInnerDart z := fun z hz ↦ by
    obtain ⟨w, hw⟩ := (H_con.isInnerDart_iff z).mp hz
    rw [hbdryCon_rev z] at hw; cases hw
  have hbdryDel_inj : Function.Injective bdryDel := fun z₁ z₂ h ↦
    Sum.inr.inj (H_del.edgeRev.injective
      ((hbdryDel_rev z₁).trans ((congrArg Sum.inl h).trans (hbdryDel_rev z₂).symm)))
  have hbdryCon_inj : Function.Injective bdryCon := fun z₁ z₂ h ↦
    Sum.inr.inj (H_con.edgeRev.injective
      ((hbdryCon_rev z₁).trans ((congrArg Sum.inl h).trans (hbdryCon_rev z₂).symm)))
  -- Orbits of `H_del.rot`
  have horb_del_inl : ∀ (dE : E.D) (hk : K (Sum.inl dE)),
      (H_del.rot.permOrbit (⟨Sum.inl dE, hk⟩ : H_del.D)).image bdryDel = L := fun dE hk ↦ by
    ext x; rw [Finset.mem_image]
    refine ⟨fun ⟨w, hw, hwx⟩ ↦ ?_, fun hxL ↦ ?_⟩
    · have hsc := ((E.vcomp B).rot.sameCycle_firstReturn_iff K).mp (H_del.rot.mem_permOrbit.mp hw)
      obtain ⟨dE', hw_eq, _⟩ := (sameCycle_sumCongr_inl_iff E.rot B.rot dE w.1).mp hsc
      have hk' : K (Sum.inl dE') := hw_eq ▸ w.2
      have hbd : bdryDel w = dE'.1 := by dsimp only [bdryDel, bdryS]; rw [hw_eq]; rfl
      exact hwx ▸ hbd ▸ (hkeep_inl_iff dE').mp hk'
    · have hx_cen : x ∈ generatorCentralBlock n i j := by
        rw [hL_eq, Finset.mem_union] at hxL
        rcases hxL with hx | hx
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
          exact (topPt_mem_generatorCentralBlock_iff n i j s).mpr hs
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
          exact (bottomPt_mem_generatorCentralBlock_iff n i j s).mpr
            (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hs).1,
              le_trans (Finset.mem_Ico.mp hs).2.le hpj⟩)
      let dE' : E.D := ⟨x, (mem_generatorBetaD_iff hij x).mpr hx_cen⟩
      have hk' : K (Sum.inl dE') := (hkeep_inl_iff dE').mpr hxL
      have hscE : E.rot.SameCycle dE dE' := (sameCycle_betaPreDiagram_iff πG dE dE').mpr
        (by rw [part_generatorPartition_of_mem hij ((mem_generatorBetaD_iff hij dE.1).mp dE.2)]
            exact hx_cen)
      have hscH : (E.vcomp B).rot.SameCycle (Sum.inl dE) (Sum.inl dE') :=
        (sameCycle_sumCongr_inl_iff E.rot B.rot dE (Sum.inl dE')).mpr ⟨dE', rfl, hscE⟩
      exact ⟨(⟨Sum.inl dE', hk'⟩ : H_del.D),
        H_del.rot.mem_permOrbit.mpr (((E.vcomp B).rot.sameCycle_firstReturn_iff K).mpr hscH), rfl⟩
  have horb_del_inr_M : ∀ (dB : B.D) (hk : K (Sum.inr dB)), dB.1 ∈ M →
      (H_del.rot.permOrbit (⟨Sum.inr dB, hk⟩ : H_del.D)).image bdryDel = M := fun dB hk hdM ↦ by
    ext x; rw [Finset.mem_image]
    refine ⟨fun ⟨w, hw, hwx⟩ ↦ ?_, fun hxM ↦ ?_⟩
    · have hsc := ((E.vcomp B).rot.sameCycle_firstReturn_iff K).mp (H_del.rot.mem_permOrbit.mp hw)
      obtain ⟨dB', hw_eq, hscB⟩ := (sameCycle_sumCongr_inr_iff E.rot B.rot dB w.1).mp hsc
      have hk' : K (Sum.inr dB') := hw_eq ▸ w.2
      have hmem_MT : dB'.1 ∈ M ∪ T_multi := by
        rw [← hpart_MT dB.1 (Finset.mem_union_left _ hdM)]
        exact (sameCycle_betaPreDiagram_iff π_base dB dB').mp hscB
      have hbd : bdryDel w = dB'.1 := by dsimp only [bdryDel, bdryS]; rw [hw_eq]; rfl
      rw [← hwx, hbd]
      exact (Finset.mem_union.mp hmem_MT).elim id fun hT ↦ absurd hT ((hkeep_inr_iff dB').mp hk')
    · let dB' : B.D := ⟨x, by rw [hpart_MT x (Finset.mem_union_left _ hxM)]; exact hMT_card3⟩
      have hk' : K (Sum.inr dB') := (hkeep_inr_iff dB').mpr
        (fun hT ↦ Finset.disjoint_left.mp hdisj_MT hxM hT)
      have hscB : B.rot.SameCycle dB dB' := (sameCycle_betaPreDiagram_iff π_base dB dB').mpr
        (by rw [hpart_MT dB.1 (Finset.mem_union_left _ hdM)]; exact Finset.mem_union_left _ hxM)
      have hscH : (E.vcomp B).rot.SameCycle (Sum.inr dB) (Sum.inr dB') :=
        (sameCycle_sumCongr_inr_iff E.rot B.rot dB (Sum.inr dB')).mpr ⟨dB', rfl, hscB⟩
      exact ⟨(⟨Sum.inr dB', hk'⟩ : H_del.D),
        H_del.rot.mem_permOrbit.mpr (((E.vcomp B).rot.sameCycle_firstReturn_iff K).mpr hscH), rfl⟩
  have horb_del_inr_rest : ∀ (Q : Finset (Fin (2 * n))), Q ∈ rest →
      ∀ (dB : B.D) (hk : K (Sum.inr dB)), dB.1 ∈ Q →
        (H_del.rot.permOrbit (⟨Sum.inr dB, hk⟩ : H_del.D)).image bdryDel = Q :=
    fun Q hQr dB hk hdQ ↦ by
      have hQb : Q ∈ π_base.1.1.parts := by
        rw [hbase]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hQr)
      have hQp_dB : π_base.1.1.part dB.1 = Q := π_base.1.1.part_eq_of_mem hQb hdQ
      have hQL : Q ≠ L := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hQr)).1
      have hQs : Q ∈ π_split.1.1.parts := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQr)
      ext x; rw [Finset.mem_image]
      refine ⟨fun ⟨w, hw, hwx⟩ ↦ ?_, fun hxQ ↦ ?_⟩
      · have hsc := ((E.vcomp B).rot.sameCycle_firstReturn_iff K).mp (H_del.rot.mem_permOrbit.mp hw)
        obtain ⟨dB', hw_eq, hscB⟩ := (sameCycle_sumCongr_inr_iff E.rot B.rot dB w.1).mp hsc
        have hbd : bdryDel w = dB'.1 := by dsimp only [bdryDel, bdryS]; rw [hw_eq]; rfl
        rw [← hwx, hbd, ← hQp_dB]
        exact (sameCycle_betaPreDiagram_iff π_base dB dB').mp hscB
      · have h3Q : 3 ≤ (π_base.1.1.part x).card := by
          rw [π_base.1.1.part_eq_of_mem hQb hxQ, ← hQp_dB]; exact dB.2
        let dB' : B.D := ⟨x, h3Q⟩
        have hk' : K (Sum.inr dB') := (hkeep_inr_iff dB').mpr fun hT ↦
          hQL (π_split.1.1.disjoint.elim hQs hLp
            (Finset.not_disjoint_iff.mpr ⟨x, hxQ, hT_sub_L hT⟩))
        have hscB : B.rot.SameCycle dB dB' := (sameCycle_betaPreDiagram_iff π_base dB dB').mpr
          (by rw [hQp_dB]; exact hxQ)
        have hscH : (E.vcomp B).rot.SameCycle (Sum.inr dB) (Sum.inr dB') :=
          (sameCycle_sumCongr_inr_iff E.rot B.rot dB (Sum.inr dB')).mpr ⟨dB', rfl, hscB⟩
        exact ⟨(⟨Sum.inr dB', hk'⟩ : H_del.D),
          H_del.rot.mem_permOrbit.mpr (((E.vcomp B).rot.sameCycle_firstReturn_iff K).mpr hscH), rfl⟩
  have hdB_M_or_rest : ∀ (dB : B.D), K (Sum.inr dB) →
      dB.1 ∈ M ∨ ∃ Q ∈ rest, dB.1 ∈ Q := fun dB hk ↦ by
    have hnT := (hkeep_inr_iff dB).mp hk
    have hpB := π_base.1.1.part_mem.mpr (Finset.mem_univ dB.1)
    rw [hbase, Finset.mem_union, Finset.mem_insert, Finset.mem_image] at hpB
    rcases hpB with (hp_MT | hp_rest) | ⟨s, _, hp_str⟩
    · have hin : dB.1 ∈ M ∪ T_multi := hp_MT ▸ π_base.1.1.mem_part_self.mpr (Finset.mem_univ _)
      exact Or.inl ((Finset.mem_union.mp hin).elim id fun hT ↦ absurd hT hnT)
    · exact Or.inr ⟨π_base.1.1.part dB.1, hp_rest,
        π_base.1.1.mem_part_self.mpr (Finset.mem_univ _)⟩
    · have hc := dB.2; rw [← hp_str, Finset.card_pair (bottomPt_ne_topPt n s s)] at hc; omega
  have hdeg_del : ∀ z : H_del.D, 2 ≤ (H_del.rot.permOrbit z).card := fun z ↦ by
    rw [← Finset.card_image_of_injective _ hbdryDel_inj]
    rcases hz : (z.1 : E.D ⊕ B.D) with dE | dB
    · have hzeq : z = (⟨Sum.inl dE, hz ▸ z.2⟩ : H_del.D) := Subtype.ext hz
      rw [hzeq, horb_del_inl dE (hz ▸ z.2)]; exact hL_card2
    · have hzeq : z = (⟨Sum.inr dB, hz ▸ z.2⟩ : H_del.D) := Subtype.ext hz
      rcases hdB_M_or_rest dB (hz ▸ z.2) with hdM | ⟨Q, hQr, hdQ⟩
      · rw [hzeq, horb_del_inr_M dB (hz ▸ z.2) hdM]; exact hM_card2
      · rw [hzeq, horb_del_inr_rest Q hQr dB (hz ▸ z.2) hdQ]
        exact π_split.two_le_card (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQr))
  -- Orbits of `H_con.rot`
  obtain ⟨hmerge_a, hmerge_b, hmerge_only, _, hmerge_inr_out⟩ :=
    sameCycle_swap_inl_inr_mul_sumCongr E.rot B.rot (uE 0) (vB 0)
  let σ_con : Perm (E.vcomp B).D := Equiv.swap (u 0) (v 0) * (E.vcomp B).rot
  have hsc_uE0_all : ∀ dE : E.D, E.rot.SameCycle (uE 0) dE := fun dE ↦
    (sameCycle_betaPreDiagram_iff πG (uE 0) dE).mpr
      (by rw [part_generatorPartition_of_mem hij
            ((mem_generatorBetaD_iff hij (uE 0).1).mp (uE 0).2)]
          exact (mem_generatorBetaD_iff hij dE.1).mp dE.2)
  have hsc_vB0_iff : ∀ dB : B.D, B.rot.SameCycle (vB 0) dB ↔ dB.1 ∈ M ∪ T_multi := fun dB ↦ by
    rw [sameCycle_betaPreDiagram_iff π_base (vB 0) dB,
      hpart_MT (vB 0).1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hcol_Icc_pj 0)))]
  have hcon_LM : ∀ z : H_con.D,
      ((∃ dE, (z.1 : E.D ⊕ B.D) = Sum.inl dE) ∨
        (∃ dB, (z.1 : E.D ⊕ B.D) = Sum.inr dB ∧ dB.1 ∈ M)) →
        (H_con.rot.permOrbit z).image bdryCon = L ∪ M := fun z hz ↦ by
    have hz_u0 : σ_con.SameCycle (Sum.inl (uE 0)) z.1 := by
      rcases hz with ⟨dE, heq⟩ | ⟨dB, heq, hdM⟩
      · rw [heq]; exact hmerge_a dE (hsc_uE0_all dE)
      · rw [heq]; exact hmerge_b dB ((hsc_vB0_iff dB).mpr (Finset.mem_union_left _ hdM))
    ext x; rw [Finset.mem_image]
    refine ⟨fun ⟨w, hw, hwx⟩ ↦ ?_, fun hxLM ↦ ?_⟩
    · have hsc := (σ_con.sameCycle_firstReturn_iff K).mp (H_con.rot.mem_permOrbit.mp hw)
      rcases hmerge_only w.1 (hz_u0.trans hsc) with ⟨dE', hw_eq, _⟩ | ⟨dB', hw_eq, hscB⟩
      · have hbd : bdryCon w = dE'.1 := by dsimp only [bdryCon, bdryS]; rw [hw_eq]; rfl
        rw [← hwx, hbd]
        exact Finset.mem_union_left _ ((hkeep_inl_iff dE').mp (hw_eq ▸ w.2))
      · have hbd : bdryCon w = dB'.1 := by dsimp only [bdryCon, bdryS]; rw [hw_eq]; rfl
        have hin : dB'.1 ∈ M ∪ T_multi := (hsc_vB0_iff dB').mp hscB
        rw [← hwx, hbd]
        exact Finset.mem_union_right _ ((Finset.mem_union.mp hin).elim id
          fun hT ↦ absurd hT ((hkeep_inr_iff dB').mp (hw_eq ▸ w.2)))
    · rcases Finset.mem_union.mp hxLM with hxL | hxM
      · have hx_cen : x ∈ generatorCentralBlock n i j := by
          rw [hL_eq, Finset.mem_union] at hxL
          rcases hxL with hx | hx
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
            exact (topPt_mem_generatorCentralBlock_iff n i j s).mpr hs
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
            exact (bottomPt_mem_generatorCentralBlock_iff n i j s).mpr
              (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hs).1,
                le_trans (Finset.mem_Ico.mp hs).2.le hpj⟩)
        let dE' : E.D := ⟨x, (mem_generatorBetaD_iff hij x).mpr hx_cen⟩
        have hk' : K (Sum.inl dE') := (hkeep_inl_iff dE').mpr hxL
        have hsc' : σ_con.SameCycle z.1 (Sum.inl dE') :=
          hz_u0.symm.trans (hmerge_a dE' (hsc_uE0_all dE'))
        exact ⟨(⟨Sum.inl dE', hk'⟩ : H_con.D),
          H_con.rot.mem_permOrbit.mpr ((σ_con.sameCycle_firstReturn_iff K).mpr hsc'), rfl⟩
      · let dB' : B.D := ⟨x, by rw [hpart_MT x (Finset.mem_union_left _ hxM)]; exact hMT_card3⟩
        have hk' : K (Sum.inr dB') := (hkeep_inr_iff dB').mpr
          (fun hT ↦ Finset.disjoint_left.mp hdisj_MT hxM hT)
        have hsc' : σ_con.SameCycle z.1 (Sum.inr dB') :=
          hz_u0.symm.trans (hmerge_b dB' ((hsc_vB0_iff dB').mpr (Finset.mem_union_left _ hxM)))
        exact ⟨(⟨Sum.inr dB', hk'⟩ : H_con.D),
          H_con.rot.mem_permOrbit.mpr ((σ_con.sameCycle_firstReturn_iff K).mpr hsc'), rfl⟩
  have horb_con_inr_rest : ∀ (Q : Finset (Fin (2 * n))), Q ∈ rest →
      ∀ (dB : B.D) (hk : K (Sum.inr dB)), dB.1 ∈ Q →
        (H_con.rot.permOrbit (⟨Sum.inr dB, hk⟩ : H_con.D)).image bdryCon = Q :=
    fun Q hQr dB hk hdQ ↦ by
      have hQb : Q ∈ π_base.1.1.parts := by
        rw [hbase]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hQr)
      have hQp_dB : π_base.1.1.part dB.1 = Q := π_base.1.1.part_eq_of_mem hQb hdQ
      have hQL : Q ≠ L := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hQr)).1
      have hQM : Q ≠ M := (Finset.mem_erase.mp hQr).1
      have hQs : Q ∈ π_split.1.1.parts := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQr)
      have hnot_vB0 : ¬ B.rot.SameCycle (vB 0) dB := fun hsc ↦ by
        rcases Finset.mem_union.mp ((hsc_vB0_iff dB).mp hsc) with hdM | hdT
        · exact hQM (π_split.1.1.disjoint.elim hQs hMp
            (Finset.not_disjoint_iff.mpr ⟨dB.1, hdQ, hdM⟩))
        · exact hQL (π_split.1.1.disjoint.elim hQs hLp
            (Finset.not_disjoint_iff.mpr ⟨dB.1, hdQ, hT_sub_L hdT⟩))
      ext x; rw [Finset.mem_image]
      refine ⟨fun ⟨w, hw, hwx⟩ ↦ ?_, fun hxQ ↦ ?_⟩
      · have hsc := (σ_con.sameCycle_firstReturn_iff K).mp (H_con.rot.mem_permOrbit.mp hw)
        obtain ⟨dB', hw_eq, hscB⟩ := (hmerge_inr_out dB hnot_vB0 w.1).mp hsc
        have hbd : bdryCon w = dB'.1 := by dsimp only [bdryCon, bdryS]; rw [hw_eq]; rfl
        rw [← hwx, hbd, ← hQp_dB]
        exact (sameCycle_betaPreDiagram_iff π_base dB dB').mp hscB
      · have h3Q : 3 ≤ (π_base.1.1.part x).card := by
          rw [π_base.1.1.part_eq_of_mem hQb hxQ, ← hQp_dB]; exact dB.2
        let dB' : B.D := ⟨x, h3Q⟩
        have hk' : K (Sum.inr dB') := (hkeep_inr_iff dB').mpr fun hT ↦
          hQL (π_split.1.1.disjoint.elim hQs hLp
            (Finset.not_disjoint_iff.mpr ⟨x, hxQ, hT_sub_L hT⟩))
        have hscB : B.rot.SameCycle dB dB' := (sameCycle_betaPreDiagram_iff π_base dB dB').mpr
          (by rw [hQp_dB]; exact hxQ)
        have hscH : σ_con.SameCycle (Sum.inr dB) (Sum.inr dB') :=
          (hmerge_inr_out dB hnot_vB0 (Sum.inr dB')).mpr ⟨dB', rfl, hscB⟩
        exact ⟨(⟨Sum.inr dB', hk'⟩ : H_con.D),
          H_con.rot.mem_permOrbit.mpr ((σ_con.sameCycle_firstReturn_iff K).mpr hscH), rfl⟩
  have hdeg_con : ∀ z : H_con.D, 2 ≤ (H_con.rot.permOrbit z).card := fun z ↦ by
    rw [← Finset.card_image_of_injective _ hbdryCon_inj]
    rcases hz : (z.1 : E.D ⊕ B.D) with dE | dB
    · rw [hcon_LM z (Or.inl ⟨dE, hz⟩)]
      exact le_trans hL_card2 (Finset.card_le_card Finset.subset_union_left)
    · rcases hdB_M_or_rest dB (hz ▸ z.2) with hdM | ⟨Q, hQr, hdQ⟩
      · rw [hcon_LM z (Or.inr ⟨dB, hz, hdM⟩)]
        exact le_trans hL_card2 (Finset.card_le_card Finset.subset_union_left)
      · have hz_eq : z = (⟨Sum.inr dB, hz ▸ z.2⟩ : H_con.D) := Subtype.ext hz
        rw [hz_eq, horb_con_inr_rest Q hQr dB (hz ▸ z.2) hdQ]
        exact π_split.two_le_card (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQr))
  -- Helper for 2-element blocks in `rest`
  have hstrand_rest : ∀ {Q : Finset (Fin (2 * n))}, Q ∈ rest → Q.card = 2 →
      ∀ k ∈ Q, H_del.boundaryPartition.part k = Q ∧ H_con.boundaryPartition.part k = Q :=
    fun {Q} hQr hcard2 k hkQ ↦ by
      have hQb : Q ∈ π_base.1.1.parts := by
        rw [hbase]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hQr)
      have hQp : π_base.1.1.part k = Q := π_base.1.1.part_eq_of_mem hQb hkQ
      have hQL : Q ≠ L := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hQr)).1
      have hQs : Q ∈ π_split.1.1.parts := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQr)
      let k' := π_base.1.1.formPerm k
      have hk'_mem : k' ∈ Q := hQp ▸ π_base.1.1.formPerm_apply_mem_part (Finset.mem_univ k)
      have hk'_ne : k' ≠ k := fun h ↦ by
        have := π_base.1.1.formPerm_apply_eq_self_iff.mp h; rw [hQp] at this; omega
      have hQpair : Q = {k, k'} := (Finset.eq_of_subset_of_card_le
        (fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hkQ)
          (fun h ↦ Finset.mem_singleton.mp h ▸ hk'_mem))
        (by rw [hcard2, Finset.card_pair hk'_ne.symm])).symm
      have hnot_top : ∀ y ∈ Q, ∀ s ∈ Finset.Icc i j, y ≠ topPt n s := fun y hyQ s hs hy ↦
        hQL (π_split.1.1.disjoint.elim hQs hLp
          (Finset.not_disjoint_iff.mpr ⟨y, hyQ,
            hy ▸ (hL_eq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))⟩))
      have hB_rev : B.edgeRev (Sum.inl k) = Sum.inl k' :=
        betaEdgeRev_strand_of_part_eq π_base hk'_ne.symm (hQp.trans hQpair)
      have hv_rev : vcompEdgeRev E B (Sum.inl k) = Sum.inl k' :=
        vcompEdgeRev_outside_pair hij B hB_rev (hnot_top k hkQ) (hnot_top k' hk'_mem)
      have hrev_sub : restrictInnerEdgeRev (E.vcomp B) K
          (keepAugOf_keepMultiDart_edgeRev_iff (E.vcomp B) u v hrev_uv) (Sum.inl k) =
          Sum.inl k' := by
        have hinj : Function.Injective
            (Sum.map (@id (Fin (2 * n)))
              (Subtype.val : {x : (E.vcomp B).D // K x} → (E.vcomp B).D)) :=
          Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
        exact hinj ((restrictInnerEdgeRev_val (E.vcomp B) K
          (keepAugOf_keepMultiDart_edgeRev_iff (E.vcomp B) u v hrev_uv) (Sum.inl k)).trans hv_rev)
      exact ⟨(part_eq_pair_of_edgeRev_inl H_del hrev_sub).2.1.trans hQpair.symm,
        (part_eq_pair_of_edgeRev_inl H_con hrev_sub).2.1.trans hQpair.symm⟩
  -- Identify `H_del.boundaryPartition = π_split.1.1`
  have hpart_del : H_del.boundaryPartition = π_split.1.1 := by
    apply Finpartition.ext_of_part; intro k _
    by_cases hkL : k ∈ L
    · have hk_cen : k ∈ generatorCentralBlock n i j := by
        rw [hL_eq, Finset.mem_union] at hkL
        rcases hkL with hx | hx
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
          exact (topPt_mem_generatorCentralBlock_iff n i j s).mpr hs
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
          exact (bottomPt_mem_generatorCentralBlock_iff n i j s).mpr
            (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hs).1,
              le_trans (Finset.mem_Ico.mp hs).2.le hpj⟩)
      let dE : E.D := ⟨k, (mem_generatorBetaD_iff hij k).mpr hk_cen⟩
      have hkK : K (Sum.inl dE) := (hkeep_inl_iff dE).mpr hkL
      have hp := part_boundaryPartition_of_outerDarts H_del bdryDel hbdryDel_rev
        (⟨Sum.inl dE, hkK⟩ : H_del.D)
      exact hp.trans ((horb_del_inl dE hkK).trans (π_split.1.1.part_eq_of_mem hLp hkL).symm)
    · by_cases hkM : k ∈ M
      · let dB : B.D := ⟨k, by rw [hpart_MT k (Finset.mem_union_left _ hkM)]; exact hMT_card3⟩
        have hkK : K (Sum.inr dB) := (hkeep_inr_iff dB).mpr
          (fun hT ↦ Finset.disjoint_left.mp hdisj_MT hkM hT)
        have hp := part_boundaryPartition_of_outerDarts H_del bdryDel hbdryDel_rev
          (⟨Sum.inr dB, hkK⟩ : H_del.D)
        exact hp.trans ((horb_del_inr_M dB hkK hkM).trans (π_split.1.1.part_eq_of_mem hMp hkM).symm)
      · let Q := π_split.1.1.part k
        have hQr : Q ∈ rest := Finset.mem_erase.mpr
          ⟨fun h ↦ hkM (h ▸ π_split.1.1.mem_part_self.mpr (Finset.mem_univ k)),
           Finset.mem_erase.mpr
             ⟨fun h ↦ hkL (h ▸ π_split.1.1.mem_part_self.mpr (Finset.mem_univ k)),
              π_split.1.1.part_mem.mpr (Finset.mem_univ k)⟩⟩
        have hkQ : k ∈ Q := π_split.1.1.mem_part_self.mpr (Finset.mem_univ k)
        by_cases hQ3 : 3 ≤ Q.card
        · have hQb : Q ∈ π_base.1.1.parts := by
            rw [hbase]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hQr)
          let dB : B.D := ⟨k, by rw [π_base.1.1.part_eq_of_mem hQb hkQ]; exact hQ3⟩
          have hkK : K (Sum.inr dB) := (hkeep_inr_iff dB).mpr (fun hT ↦ hkL (hT_sub_L hT))
          have hp := part_boundaryPartition_of_outerDarts H_del bdryDel hbdryDel_rev
            (⟨Sum.inr dB, hkK⟩ : H_del.D)
          exact hp.trans (horb_del_inr_rest Q hQr dB hkK hkQ)
        · have hge2 : 2 ≤ Q.card :=
            π_split.two_le_card (π_split.1.1.part_mem.mpr (Finset.mem_univ k))
          exact (hstrand_rest hQr (by omega) k hkQ).1
  -- Identify `H_con.boundaryPartition = π_merged.1.1`
  have hpart_con : H_con.boundaryPartition = π_merged.1.1 := by
    apply Finpartition.ext_of_part; intro k _
    have hLM_mem : L ∪ M ∈ π_merged.1.1.parts := by
      rw [hmerged]; exact Finset.mem_insert_self _ _
    by_cases hkL : k ∈ L
    · have hk_cen : k ∈ generatorCentralBlock n i j := by
        rw [hL_eq, Finset.mem_union] at hkL
        rcases hkL with hx | hx
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
          exact (topPt_mem_generatorCentralBlock_iff n i j s).mpr hs
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
          exact (bottomPt_mem_generatorCentralBlock_iff n i j s).mpr
            (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hs).1,
              le_trans (Finset.mem_Ico.mp hs).2.le hpj⟩)
      let dE : E.D := ⟨k, (mem_generatorBetaD_iff hij k).mpr hk_cen⟩
      have hkK : K (Sum.inl dE) := (hkeep_inl_iff dE).mpr hkL
      have hp := part_boundaryPartition_of_outerDarts H_con bdryCon hbdryCon_rev
        (⟨Sum.inl dE, hkK⟩ : H_con.D)
      exact hp.trans ((hcon_LM (⟨Sum.inl dE, hkK⟩ : H_con.D) (Or.inl ⟨dE, rfl⟩)).trans
        (π_merged.1.1.part_eq_of_mem hLM_mem (Finset.mem_union_left _ hkL)).symm)
    · by_cases hkM : k ∈ M
      · let dB : B.D := ⟨k, by rw [hpart_MT k (Finset.mem_union_left _ hkM)]; exact hMT_card3⟩
        have hkK : K (Sum.inr dB) := (hkeep_inr_iff dB).mpr
          (fun hT ↦ Finset.disjoint_left.mp hdisj_MT hkM hT)
        have hp := part_boundaryPartition_of_outerDarts H_con bdryCon hbdryCon_rev
          (⟨Sum.inr dB, hkK⟩ : H_con.D)
        exact hp.trans ((hcon_LM (⟨Sum.inr dB, hkK⟩ : H_con.D) (Or.inr ⟨dB, rfl, hkM⟩)).trans
          (π_merged.1.1.part_eq_of_mem hLM_mem (Finset.mem_union_right _ hkM)).symm)
      · let Q := π_split.1.1.part k
        have hQr : Q ∈ rest := Finset.mem_erase.mpr
          ⟨fun h ↦ hkM (h ▸ π_split.1.1.mem_part_self.mpr (Finset.mem_univ k)),
           Finset.mem_erase.mpr
             ⟨fun h ↦ hkL (h ▸ π_split.1.1.mem_part_self.mpr (Finset.mem_univ k)),
              π_split.1.1.part_mem.mpr (Finset.mem_univ k)⟩⟩
        have hkQ : k ∈ Q := π_split.1.1.mem_part_self.mpr (Finset.mem_univ k)
        have hQm : Q ∈ π_merged.1.1.parts := by
          rw [hmerged]; exact Finset.mem_insert_of_mem hQr
        have hQp_m : π_merged.1.1.part k = Q := π_merged.1.1.part_eq_of_mem hQm hkQ
        rw [hQp_m]
        by_cases hQ3 : 3 ≤ Q.card
        · have hQb : Q ∈ π_base.1.1.parts := by
            rw [hbase]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hQr)
          let dB : B.D := ⟨k, by rw [π_base.1.1.part_eq_of_mem hQb hkQ]; exact hQ3⟩
          have hkK : K (Sum.inr dB) := (hkeep_inr_iff dB).mpr (fun hT ↦ hkL (hT_sub_L hT))
          have hp := part_boundaryPartition_of_outerDarts H_con bdryCon hbdryCon_rev
            (⟨Sum.inr dB, hkK⟩ : H_con.D)
          exact hp.trans (horb_con_inr_rest Q hQr dB hkK hkQ)
        · have hge2 : 2 ≤ Q.card :=
            π_split.two_le_card (π_split.1.1.part_mem.mpr (Finset.mem_univ k))
          exact (hstrand_rest hQr (by omega) k hkQ).2
  have hcir := isEmpty_vcomp_circles_generator_left i j hij π_base
  have hcls_del : diagramClass n (ChromaticDiagram.mk H_del) = basisElem n (beta n π_split) :=
    diagramClass_eq_beta_of_noInner_two_le hn H_del π_split hno_del hcir hdeg_del hpart_del
  have hcls_con : diagramClass n (ChromaticDiagram.mk H_con) = basisElem n (beta n π_merged) :=
    diagramClass_eq_beta_of_noInner_two_le hn H_con π_merged hno_con hcir hdeg_con hpart_con
  rw [← hcls_del, hdel_formula, hprod, hcls_con, hm_eq]

end Papers.arxiv_2401_06095
