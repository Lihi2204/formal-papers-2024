module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "On large submodules in
   Hilbert C⁎-modules", arXiv:2402.07288, https://arxiv.org/abs/2402.07288, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128781. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Compact
public import Papers.arxiv_2402_07288.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Right Ideals of Compact Operators Related to a Submodule

This module formalizes Section 6 of V. Manuilov, "On large submodules in Hilbert $C^*$-modules",
using only standard Lean axioms. For a right Hilbert $C^*$-module `N` over a (possibly non-unital)
$C^*$-algebra `A`, we associate to each right $A$-submodule `M ⊆ N` the right ideal
`J_M = {T ∈ 𝕂(N) | Ran T ⊆ M}` of the compact operator $C^*$-algebra `𝕂(N)`, prove that `J_M` is
closed whenever `M` is closed, establish the rank-one approximation lemma via the non-unital
continuous functional calculus, and prove Theorem 6.1:

* `M` is essential in `N` if and only if `J_M` is essential in `𝕂(N)`.
* `M` is thick in `N` if and only if `J_M` is thick in `𝕂(N)`.
-/

public section

open MulOpposite Filter Topology CStarModule
open scoped ComplexOrder

namespace Papers.arxiv_2402_07288

section CompactRankOne

variable {A N : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [SMul Aᵐᵒᵖ N] [CStarModule Aᵐᵒᵖ N]

/-- The rank-one elementary operator `θ_{x, y} : z ↦ x · ⟨y, z⟩_A` as an element of the compact
operator $C^*$-algebra `𝕂(N) = compactSubalgebra Aᵐᵒᵖ N`. -/
noncomputable def compactRankOne (x y : N) :
    AdjointableEnd.compactSubalgebra Aᵐᵒᵖ N :=
  ⟨AdjointableMap.rankOne Aᵐᵒᵖ x y,
    AdjointableEnd.mem_compactSubalgebra_iff.mpr (AdjointableEnd.rankOne_mem_compactIdeal x y)⟩

lemma compactRankOne_coe (x y : N) :
    ((compactRankOne (A := A) x y : AdjointableEnd.compactSubalgebra Aᵐᵒᵖ N) :
      AdjointableEnd Aᵐᵒᵖ N) = AdjointableMap.rankOne Aᵐᵒᵖ x y := by rfl

@[simp]
lemma compactRankOne_apply (x y z : N) :
    (compactRankOne (A := A) x y).1 z = op (cstarInner A y z) • x := by
  rw [compactRankOne_coe, AdjointableMap.rankOne_apply, cstarInner_def, op_unop]

lemma mul_compactRankOne (T : AdjointableEnd.compactSubalgebra Aᵐᵒᵖ N) (x y : N) :
    T * compactRankOne (A := A) x y = compactRankOne (A := A) (T.1 x) y := by
  apply Subtype.ext
  exact AdjointableMap.mul_rankOne T.1 x y

lemma compactRankOne_self_ne_zero {n : N} (hn : n ≠ 0) :
    compactRankOne (A := A) n n ≠ 0 := by
  intro h0
  have h1 : (compactRankOne (A := A) n n).1 n = 0 := by
    rw [h0]
    rfl
  rw [compactRankOne_apply] at h1
  exact op_cstarInner_self_smul_ne_zero hn h1

/-- The range of an adjointable endomorphism `S` as a right $A$-submodule of `N`. -/
private noncomputable def rangeSubmodule (S : AdjointableEnd Aᵐᵒᵖ N) : CStarSubmodule A N where
  toSubmodule :=
    { carrier := Set.range S
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add S x y⟩
      zero_mem' := ⟨0, map_zero S⟩
      smul_mem' := by
        rintro c _ ⟨x, rfl⟩
        exact ⟨c • x, map_smul S c x⟩ }
  op_smul_mem' := by
    rintro _ ⟨x, rfl⟩ a
    exact ⟨op a • x, S.map_op_smul (op a) x⟩

/-- **Rank-one approximation lemma**: for every `m ∈ N` and `ε > 0`, there exists `x ∈ N` such
that `‖m - θ_{m, m}(x)‖ < ε`. Proved directly via the non-unital continuous functional calculus
applied to `b = ⟨m, m⟩_A ≥ 0` with `f_δ(t) = t / (t + δ)^2` for `δ = ε^2 / 2`. -/
theorem exists_rankOne_approx (m : N) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : N, ‖m - (compactRankOne (A := A) m m).1 x‖ < ε := by
  set b : A := cstarInner A m m
  have hb_nonneg : 0 ≤ b := cstarInner_self_nonneg m
  have hb_sa : IsSelfAdjoint b := hb_nonneg.isSelfAdjoint
  set δ : ℝ := ε ^ 2 / 2
  have hδ : 0 < δ := by positivity
  let f : ℝ → ℝ := fun t ↦ t / (t + δ) ^ 2
  let g : ℝ → ℝ := fun t ↦ t * (1 - t * f t) ^ 2
  have hsub : quasispectrum ℝ b ⊆ Set.Ici 0 := fun t ht ↦
    quasispectrum_nonneg_of_nonneg b hb_nonneg t ht
  have hf_cont : ContinuousOn f (quasispectrum ℝ b) := by
    refine ContinuousOn.mono ?_ hsub
    refine continuousOn_id.div ?_ ?_
    · exact (continuousOn_id.add continuousOn_const).pow 2
    · intro t ht
      have hpos : 0 < t + δ := add_pos_of_nonneg_of_pos ht hδ
      exact pow_ne_zero 2 hpos.ne'
  have hf0 : f 0 = 0 := by simp [f]
  have htf_cont : ContinuousOn (fun t ↦ t * f t) (quasispectrum ℝ b) :=
    continuousOn_id.mul hf_cont
  have htf0 : (0 : ℝ) * f 0 = 0 := by simp
  set a : A := cfcₙ f b
  have ha_sa : IsSelfAdjoint a := cfcₙ_predicate f b
  refine ⟨op a • m, ?_⟩
  have hba : b * a = cfcₙ (fun t ↦ t * f t) b := by
    have h1 : b = cfcₙ (id : ℝ → ℝ) b := (cfcₙ_id' ℝ b).symm
    conv_lhs => rw [h1]
    exact (cfcₙ_mul (id : ℝ → ℝ) f b continuousOn_id rfl hf_cont hf0).symm
  have hab : a * b = cfcₙ (fun t ↦ t * f t) b := by
    have h1 : b = cfcₙ (id : ℝ → ℝ) b := (cfcₙ_id' ℝ b).symm
    conv_lhs => rw [h1]
    rw [← cfcₙ_mul f (id : ℝ → ℝ) b hf_cont hf0 continuousOn_id rfl]
    refine cfcₙ_congr fun t _ ↦ by simp [mul_comm]
  have hba_star : star (b * a) = b * a := by
    rw [star_mul, ha_sa.star_eq, hb_sa.star_eq, hab, hba]
  have hinner : cstarInner A (m - (compactRankOne (A := A) m m).1 (op a • m))
      (m - (compactRankOne (A := A) m m).1 (op a • m)) = cfcₙ g b := by
    rw [compactRankOne_apply, cstarInner_op_smul_right]
    change cstarInner A (m - op (b * a) • m) (m - op (b * a) • m) = cfcₙ g b
    simp only [cstarInner_sub_left, cstarInner_sub_right, cstarInner_op_smul_left,
      cstarInner_op_smul_right, hba_star]
    rw [sub_mul]
    change b - (b * a) * b - (b * (b * a) - (b * a) * b * (b * a)) = cfcₙ g b
    have h1 : b = cfcₙ (id : ℝ → ℝ) b := (cfcₙ_id' ℝ b).symm
    have h2 : b * (b * a) = cfcₙ (fun t ↦ t * (t * f t)) b :=
      (congrArg₂ (· * ·) h1 hba).trans
        (cfcₙ_mul (id : ℝ → ℝ) (fun t ↦ t * f t) b continuousOn_id rfl htf_cont htf0).symm
    have h3 : (b * a) * b = cfcₙ (fun t ↦ (t * f t) * t) b :=
      (congrArg₂ (· * ·) hba h1).trans
        (cfcₙ_mul (fun t ↦ t * f t) (id : ℝ → ℝ) b htf_cont htf0 continuousOn_id rfl).symm
    have h4 : (b * a) * b * (b * a) = cfcₙ (fun t ↦ (t * f t) * t * (t * f t)) b :=
      (congrArg₂ (· * ·) h3 hba).trans
        (cfcₙ_mul (fun t ↦ (t * f t) * t) (fun t ↦ t * f t) b
          (htf_cont.mul continuousOn_id) (by simp) htf_cont htf0).symm
    rw [h4, h2, h3]
    conv_lhs => arg 1; arg 1; rw [h1]
    rw [← cfcₙ_sub (id : ℝ → ℝ) (fun t ↦ (t * f t) * t) b
        continuousOn_id rfl (htf_cont.mul continuousOn_id) (by simp)]
    rw [← cfcₙ_sub (fun t ↦ t * (t * f t)) (fun t ↦ (t * f t) * t * (t * f t)) b
        (continuousOn_id.mul htf_cont) (by simp)
        ((htf_cont.mul continuousOn_id).mul htf_cont) (by simp)]
    rw [← cfcₙ_sub (fun x ↦ id x - x * f x * x)
        (fun x ↦ x * (x * f x) - x * f x * x * (x * f x)) b
        (continuousOn_id.sub (htf_cont.mul continuousOn_id)) (by simp)
        ((continuousOn_id.mul htf_cont).sub ((htf_cont.mul continuousOn_id).mul htf_cont))
        (by simp)]
    refine cfcₙ_congr fun t _ ↦ ?_
    dsimp only [g, id_eq]
    ring
  have hnorm_le : ‖cfcₙ g b‖ ≤ δ := by
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht0 : 0 ≤ t := hsub ht
    have hpos : 0 < t + δ := add_pos_of_nonneg_of_pos ht0 hδ
    have hg_nonneg : 0 ≤ g t := mul_nonneg ht0 (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hg_nonneg]
    have hden : 0 < (t + δ) ^ 4 := pow_pos hpos 4
    have hmul : g t * (t + δ) ^ 4 ≤ δ * (t + δ) ^ 4 := by
      have hgt : g t * (t + δ) ^ 4 = t * (2 * t * δ + δ ^ 2) ^ 2 := by
        dsimp only [g, f]
        field_simp [hpos.ne']
        ring
      have hdiff : δ * (t + δ) ^ 4 - t * (2 * t * δ + δ ^ 2) ^ 2 =
          δ * t ^ 4 + 2 * t ^ 2 * δ ^ 3 + 3 * t * δ ^ 4 + δ ^ 5 := by ring
      have hnn : 0 ≤ δ * t ^ 4 + 2 * t ^ 2 * δ ^ 3 + 3 * t * δ ^ 4 + δ ^ 5 := by positivity
      linarith
    exact le_of_mul_le_mul_right hmul hden
  have hsq : ‖m - (compactRankOne (A := A) m m).1 (op a • m)‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq_norm_cstarInner (A := A), hinner]
    calc ‖cfcₙ g b‖ ≤ δ := hnorm_le
      _ < ε ^ 2 := by dsimp only [δ]; linarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg (m - (compactRankOne (A := A) m m).1 (op a • m))]

end CompactRankOne

section CompactIdeals

variable {A N : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [SMul Aᵐᵒᵖ N] [CStarModule Aᵐᵒᵖ N] [CompleteSpace N]

/-- The right ideal `J_M = {T ∈ 𝕂(N) | Ran T ⊆ M}` of compact operators whose range lies in a
right $A$-submodule `M ⊆ N`. -/
def compactRangeIdeal (M : CStarSubmodule A N) :
    RightIdeal (AdjointableEnd.compactSubalgebra Aᵐᵒᵖ N) where
  toSubmodule :=
    { carrier := {T | ∀ z : N, T.1 z ∈ M}
      add_mem' := fun hT hS z ↦ M.add_mem (hT z) (hS z)
      zero_mem' := fun _ ↦ M.zero_mem
      smul_mem' := fun c _ hT z ↦ M.smul_mem c (hT z) }
  mul_mem_right' := fun hT S z ↦ hT (S.1 z)

lemma compactRangeIdeal_def (M : CStarSubmodule A N) :
    (compactRangeIdeal M : Set (AdjointableEnd.compactSubalgebra Aᵐᵒᵖ N)) =
      {T | ∀ z : N, T.1 z ∈ M} := by rfl

@[simp]
lemma mem_compactRangeIdeal {M : CStarSubmodule A N}
    {T : AdjointableEnd.compactSubalgebra Aᵐᵒᵖ N} :
    T ∈ compactRangeIdeal M ↔ ∀ z : N, T.1 z ∈ M := by rfl

/-- If `M ⊆ N` is a closed right $A$-submodule, then `J_M` is a closed right ideal of `𝕂(N)`. -/
theorem isClosed_compactRangeIdeal {M : CStarSubmodule A N} (hM : IsClosed (M : Set N)) :
    IsClosed (compactRangeIdeal M : Set (AdjointableEnd.compactSubalgebra Aᵐᵒᵖ N)) := by
  have hEq : (compactRangeIdeal M : Set (AdjointableEnd.compactSubalgebra Aᵐᵒᵖ N)) =
      ⋂ z : N, (fun T : AdjointableEnd.compactSubalgebra Aᵐᵒᵖ N ↦ T.1 z) ⁻¹' (M : Set N) := by
    ext T
    simp only [SetLike.mem_coe, mem_compactRangeIdeal, Set.mem_iInter, Set.mem_preimage]
  rw [hEq]
  refine isClosed_iInter fun z ↦ hM.preimage ?_
  have hcont_val : Continuous (Subtype.val :
      AdjointableEnd.compactSubalgebra Aᵐᵒᵖ N → AdjointableEnd Aᵐᵒᵖ N) := continuous_subtype_val
  have hcont_clm : Continuous (AdjointableMap.toContinuousLinearMap :
      AdjointableEnd Aᵐᵒᵖ N → N →L[ℂ] N) :=
    (Isometry.of_dist_eq fun (T₁ T₂ : AdjointableEnd Aᵐᵒᵖ N) ↦ by
      rw [dist_eq_norm, dist_eq_norm]; rfl).continuous
  have hcont_eval : Continuous (fun f : N →L[ℂ] N ↦ f z) :=
    (ContinuousLinearMap.apply ℂ N z).continuous
  exact hcont_eval.comp (hcont_clm.comp hcont_val)

/-- For every `m ∈ M` and `y ∈ N`, the rank-one operator `θ_{m, y}` lies in `J_M`. -/
lemma compactRankOne_mem_compactRangeIdeal {M : CStarSubmodule A N} {m : N} (hm : m ∈ M) (y : N) :
    compactRankOne (A := A) m y ∈ compactRangeIdeal M := by
  rw [mem_compactRangeIdeal]
  intro z
  rw [compactRankOne_apply]
  exact M.op_smul_mem hm (cstarInner A y z)

/-- **Theorem 6.1 (part 1)**: A right $A$-submodule `M ⊆ N` is essential in `N` if and only if
the corresponding right ideal `J_M` is essential in `𝕂(N)`. -/
theorem isEssentialSubmodule_iff_isEssential_compactRangeIdeal (M : CStarSubmodule A N) :
    IsEssentialSubmodule M ↔ IsEssentialRightIdeal (compactRangeIdeal M) := by
  constructor
  · intro hM
    rw [isEssentialSubmodule_def] at hM
    rw [isEssentialRightIdeal_iff_prime, isEssentialRightIdeal'_def]
    intro S hS
    have hSne : ∃ z : N, S.1 z ≠ 0 := by
      by_contra h
      push Not at h
      apply hS
      apply Subtype.ext
      ext z
      exact h z
    obtain ⟨z₀, hz₀⟩ := hSne
    obtain ⟨m', hm'M, ⟨u, hu⟩, hm'0⟩ := hM (rangeSubmodule S.1) ⟨S.1 z₀, ⟨z₀, rfl⟩, hz₀⟩
    refine ⟨compactRankOne (A := A) u m', ?_, ?_⟩
    · rw [mul_compactRankOne, hu]
      exact compactRankOne_mem_compactRangeIdeal hm'M m'
    · rw [mul_compactRankOne, hu]
      exact compactRankOne_self_ne_zero hm'0
  · intro hJ
    rw [isEssentialRightIdeal_iff_prime, isEssentialRightIdeal'_def] at hJ
    rw [isEssentialSubmodule_iff_prime, isEssentialSubmodule'_def]
    intro n hn
    obtain ⟨T, hST_mem, hST_ne⟩ := hJ (compactRankOne (A := A) n n)
      (compactRankOne_self_ne_zero hn)
    have hex : ∃ x : N, (compactRankOne (A := A) n n * T).1 x ≠ 0 := by
      by_contra h
      push Not at h
      apply hST_ne
      apply Subtype.ext
      ext x
      exact h x
    obtain ⟨x, hx⟩ := hex
    have hmem : (compactRankOne (A := A) n n * T).1 x ∈ M := (mem_compactRangeIdeal.mp hST_mem) x
    change (compactRankOne (A := A) n n).1 (T.1 x) ∈ M at hmem
    change (compactRankOne (A := A) n n).1 (T.1 x) ≠ 0 at hx
    rw [compactRankOne_apply] at hmem hx
    exact ⟨cstarInner A n (T.1 x), hmem, hx⟩

/-- **Theorem 6.1 (part 2)**: A right $A$-submodule `M ⊆ N` is thick in `N` if and only if
the corresponding right ideal `J_M` is thick in `𝕂(N)`. -/
theorem isThickSubmodule_iff_isThick_compactRangeIdeal (M : CStarSubmodule A N) :
    IsThickSubmodule M ↔ IsThickRightIdeal (compactRangeIdeal M) := by
  constructor
  · intro hM
    rw [isThickRightIdeal_def]
    intro S hS
    have hSm : ∀ m ∈ M, S.1 m = 0 := by
      intro m hm
      have hSθ : S * compactRankOne (A := A) m m = 0 :=
        hS _ (compactRankOne_mem_compactRangeIdeal hm m)
      by_contra hne
      have hSm_pos : 0 < ‖S.1 m‖ := norm_pos_iff.mpr hne
      have hS_pos : 0 < ‖S.1‖ := by
        have hle : ‖S.1 m‖ ≤ ‖S.1‖ * ‖m‖ := S.1.toContinuousLinearMap.le_opNorm m
        by_contra h0
        push Not at h0
        have hS0 : ‖S.1‖ = 0 := le_antisymm h0 (norm_nonneg _)
        rw [hS0, zero_mul] at hle
        linarith
      have hε : 0 < ‖S.1 m‖ / ‖S.1‖ := div_pos hSm_pos hS_pos
      obtain ⟨x, hx⟩ := exists_rankOne_approx (A := A) m hε
      have h0 : S.1 ((compactRankOne (A := A) m m).1 x) = 0 := by
        have h1 : (S * compactRankOne (A := A) m m).1 x = 0 := by
          rw [hSθ]
          rfl
        exact h1
      have hdiff : S.1 m = S.1 (m - (compactRankOne (A := A) m m).1 x) := by
        rw [map_sub, h0, sub_zero]
      have hlt : ‖S.1 m‖ < ‖S.1 m‖ := by
        calc ‖S.1 m‖ = ‖S.1 (m - (compactRankOne (A := A) m m).1 x)‖ := by rw [hdiff]
          _ ≤ ‖S.1‖ * ‖m - (compactRankOne (A := A) m m).1 x‖ :=
            S.1.toContinuousLinearMap.le_opNorm _
          _ < ‖S.1‖ * (‖S.1 m‖ / ‖S.1‖) := mul_lt_mul_of_pos_left hx hS_pos
          _ = ‖S.1 m‖ := mul_div_cancel₀ _ hS_pos.ne'
      exact lt_irrefl _ hlt
    by_contra hS0
    have hex : ∃ n : N, S.1 n ≠ 0 := by
      by_contra h
      push Not at h
      apply hS0
      apply Subtype.ext
      ext n
      exact h n
    obtain ⟨n, hn⟩ := hex
    set n' : N := S.1.adjoint (S.1 n)
    have hn'_ne : n' ≠ 0 := by
      intro h0
      have h1 : cstarInner A n' n = 0 := by rw [h0, cstarInner_zero_left]
      have h2 : cstarInner A n' n = cstarInner A (S.1 n) (S.1 n) := by
        simp only [n', cstarInner_def, ← AdjointableMap.inner_map_right]
      rw [h2, cstarInner_self_eq_zero] at h1
      exact hn h1
    have hn'_perp : ∀ m ∈ M, cstarInner A n' m = 0 := by
      intro m hm
      calc cstarInner A n' m = unop (inner Aᵐᵒᵖ (S.1.adjoint (S.1 n)) m) := by
            rw [cstarInner_def]
        _ = unop (inner Aᵐᵒᵖ (S.1 n) (S.1 m)) := by rw [AdjointableMap.inner_map_right]
        _ = cstarInner A (S.1 n) (S.1 m) := by rw [cstarInner_def]
        _ = 0 := by rw [hSm m hm, cstarInner_zero_right]
    exact hn'_ne ((isThickSubmodule_iff M).mp hM n' hn'_perp)
  · intro hJ
    rw [isThickRightIdeal_def] at hJ
    rw [isThickSubmodule_iff]
    intro n hn
    by_contra hn0
    have hS_ann : ∀ T ∈ compactRangeIdeal M, compactRankOne (A := A) n n * T = 0 := by
      intro T hT
      apply Subtype.ext
      ext z
      change (compactRankOne (A := A) n n).1 (T.1 z) = 0
      rw [compactRankOne_apply, hn (T.1 z) ((mem_compactRangeIdeal.mp hT) z), op_zero,
        CStarModule.zero_op_smul]
    exact compactRankOne_self_ne_zero hn0 (hJ (compactRankOne (A := A) n n) hS_ann)

end CompactIdeals

end Papers.arxiv_2402_07288
