module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid R. Asadi, Eric Culf, Alex May, "Rank
   lower bounds on non-local quantum computation", arXiv:2402.18647,
   https://arxiv.org/abs/2402.18647. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18647.DiamondNorm
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Von Neumann minimax and Kretschmann–Schlingemann–Werner Stinespring continuity

Proves a finite-dimensional Von Neumann minimax theorem from geometric Hahn–Banach separation,
then derives the Kretschmann–Schlingemann–Werner (KSW) continuity theorem for Stinespring
dilations and complementary channels:
if two quantum channels `Φ₁, Φ₂` satisfy `‖Φ₁ - Φ₂‖_◇ ≤ ε`, then there exists a recovery channel
`R` between their Stinespring environments such that `‖R ∘ Φ₁^c - Φ₂^c‖_◇ ≤ 2 √ε`.

This theorem provides both directions of the equivalence between conditional disclosure of
quantum secrets (CDQS) and `f`-routing (Theorem 14 / `thm:CDQSandfRouting` in
`arXiv:2402.18647`).

## Main results

* `Papers.arxiv_2402_18647.minimax_exists_ge`: minimax existence for continuous bilinear maps
  on a compact convex set against a convex set.
* `Papers.arxiv_2402_18647.exists_complementary_channel_close`: full KSW complementary-channel
  continuity theorem.
* `Papers.arxiv_2402_18647.exists_constChan_complementary_close`: privacy of the complementary
  channel from approximate invertibility (`‖D ∘ Φ - id‖_◇ ≤ ε`).
* `Papers.arxiv_2402_18647.exists_decoder_complementary_close`: approximate invertibility of the
  complementary channel from privacy (`‖Φ - const(σ)‖_◇ ≤ δ`).
-/

public section

namespace Papers.arxiv_2402_18647

open Matrix Cslib.Quantum Finset QuantumChannel
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Von Neumann minimax via Hahn–Banach separation -/

/-- **Von Neumann minimax existence**: let `K ⊆ X` be nonempty, compact, and convex, `L ⊆ Y` be
convex, and `B : X → Y → ℝ` be `ℝ`-bilinear and continuous in the first argument. If for every
`y ∈ L` there exists `x ∈ K` with `c ≤ B x y`, then there exists a single `x ∈ K` such that
`c ≤ B x y` for all `y ∈ L`. -/
theorem minimax_exists_ge {X Y : Type*}
    [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    {K : Set X} {L : Set Y}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hL_conv : Convex ℝ L)
    (B : X → Y → ℝ)
    (hB_cont : ∀ y, Continuous (fun x => B x y))
    (hB_addL : ∀ y x₁ x₂, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hB_smulL : ∀ y (a : ℝ) x, B (a • x) y = a * B x y)
    (hB_addR : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hB_smulR : ∀ x (a : ℝ) y, B x (a • y) = a * B x y)
    (c : ℝ) (h : ∀ y ∈ L, ∃ x ∈ K, c ≤ B x y) :
    ∃ x ∈ K, ∀ y ∈ L, c ≤ B x y := by
  classical
  by_contra hnone
  push Not at hnone
  let F : L → Set X := fun y => {x | c ≤ B x y.1}
  have hF_closed : ∀ y : L, IsClosed (F y) := fun y =>
    isClosed_le continuous_const (hB_cont y.1)
  have hinter : K ∩ ⋂ y : L, F y = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hall
    obtain ⟨y, hyL, hyB⟩ := hnone x hx
    exact not_lt.mpr (hall ⟨y, hyL⟩) hyB
  obtain ⟨t, ht_empty⟩ :=
    hK_comp.elim_finite_subfamily_closed F hF_closed (Set.disjoint_iff_inter_eq_empty.mpr hinter)
  have ht_ne : t.Nonempty := by
    by_contra hte
    rw [Finset.not_nonempty_iff_eq_empty] at hte
    subst hte
    obtain ⟨x₀, hx₀⟩ := hK_ne
    exact Set.disjoint_left.mp ht_empty hx₀ (by simp)
  let m := t.card
  let e : Fin m ≃ ↥t := (finCongr (Fintype.card_coe t).symm).trans (Fintype.equivFin ↥t).symm
  let yFin : Fin m → Y := fun i => (e i).1.1
  have hyFin_mem : ∀ i, yFin i ∈ L := fun i => (e i).1.2
  let Φ : X →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x i => B x (yFin i)
      map_add' := fun x₁ x₂ => funext fun i => hB_addL (yFin i) x₁ x₂
      map_smul' := fun a x => funext fun i => hB_smulL (yFin i) a x }
  have hΦ_cont : Continuous Φ := continuous_pi fun i => hB_cont (yFin i)
  let S : Set (Fin m → ℝ) := Φ '' K
  let D : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Ici c
  have hS_conv : Convex ℝ S := hK_conv.linear_image Φ
  have hS_comp : IsCompact S := hK_comp.image hΦ_cont
  have hD_conv : Convex ℝ D := convex_pi fun _ _ => convex_Ici c
  have hD_closed : IsClosed D := isClosed_set_pi fun _ _ => isClosed_Ici
  have hdisj : Disjoint S D := by
    rw [Set.disjoint_left]
    rintro v ⟨x, hxK, rfl⟩ hvD
    have hx_mem : x ∈ ⋂ y ∈ t, F y := by
      refine Set.mem_iInter₂.mpr fun y hy => ?_
      let i : Fin m := e.symm ⟨y, hy⟩
      have hi : yFin i = y.1 := by
        dsimp only [yFin, i]
        rw [Equiv.apply_symm_apply]
      have hge : c ≤ Φ x i := hvD i (Set.mem_univ i)
      simpa only [F, Set.mem_ofPred_eq, Φ, LinearMap.coe_mk, AddHom.coe_mk, hi] using hge
    exact Set.disjoint_left.mp ht_empty hxK hx_mem
  obtain ⟨ℓ, u, v, hSu, huv, hDv⟩ :=
    geometric_hahn_banach_compact_closed hS_conv hS_comp hD_conv hD_closed hdisj
  let w : Fin m → ℝ := fun i => ℓ (Pi.single i 1)
  have hℓ_eq : ∀ z : Fin m → ℝ, ℓ z = ∑ i, w i * z i := by
    intro z
    have hz : z = ∑ i, z i • Pi.single (M := fun _ : Fin m => ℝ) i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hw_nonneg : ∀ i, 0 ≤ w i := by
    intro i
    by_contra hneg
    push Not at hneg
    let z0 : Fin m → ℝ := fun _ => c
    let M : ℝ := (|ℓ z0 - v| + 1) / (-w i)
    have hM_pos : 0 < M := div_pos (by positivity) (neg_pos.mpr hneg)
    let z : Fin m → ℝ := z0 + M • Pi.single i 1
    have hzD : z ∈ D := by
      intro j _
      rw [Set.mem_Ici]
      dsimp only [z, z0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hij : j = i
      · subst hij; simp only [Pi.single_eq_same, mul_one]; linarith
      · simp only [Pi.single_eq_of_ne hij, mul_zero, add_zero, le_refl]
    have hlt := hDv z hzD
    rw [map_add, map_smul, smul_eq_mul] at hlt
    have hMw : M * w i = -(|ℓ z0 - v| + 1) := by
      dsimp only [M]
      have hwne : w i ≠ 0 := ne_of_lt hneg
      field_simp
    have hlt2 : v < ℓ z0 - (|ℓ z0 - v| + 1) := by
      change v < ℓ z0 + M * w i at hlt
      linarith [hlt, hMw]
    linarith [le_abs_self (ℓ z0 - v)]
  have hw_sum_pos : 0 < ∑ i, w i := by
    by_contra hle
    push Not at hle
    have hzero : ∑ i, w i = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ => hw_nonneg i)
    have hwall : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw_nonneg j).mp hzero i (Finset.mem_univ i)
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have h1 : ℓ (Φ x₀) < u := hSu (Φ x₀) ⟨x₀, hx₀, rfl⟩
    have h2 : v < ℓ (fun _ => c) := hDv (fun _ => c) (fun _ _ => le_refl c)
    rw [hℓ_eq] at h1 h2
    simp only [hwall, zero_mul, Finset.sum_const_zero] at h1 h2
    linarith
  let W := ∑ i, w i
  let p : Fin m → ℝ := fun i => w i / W
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw_nonneg i) hw_sum_pos.le
  have hp_sum : ∑ i, p i = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self hw_sum_pos.ne'
  let yStar : Y := ∑ i, p i • yFin i
  have hyStar_mem : yStar ∈ L :=
    hL_conv.sum_mem (fun i _ => hp_nonneg i) hp_sum (fun i _ => hyFin_mem i)
  obtain ⟨xStar, hxStarK, hxStar_ge⟩ := h yStar hyStar_mem
  have hB_yStar : B xStar yStar = (∑ i, w i * B xStar (yFin i)) / W := by
    have hsumR : ∀ (s : Finset (Fin m)) (g : Fin m → Y),
        B xStar (∑ i ∈ s, g i) = ∑ i ∈ s, B xStar (g i) := by
      intro s g
      induction s using Finset.induction_on with
      | empty =>
        have h0 : B xStar 0 = 0 := by
          have := hB_smulR xStar 0 0; simpa using this
        simpa using h0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hB_addR, ih]
    rw [hsumR]
    simp_rw [hB_smulR, p, div_mul_eq_mul_div, Finset.sum_div]
  have h1 : ℓ (Φ xStar) < u := hSu (Φ xStar) ⟨xStar, hxStarK, rfl⟩
  have h2 : v < ℓ (fun _ => c) := hDv (fun _ => c) (fun _ _ => le_refl c)
  rw [hℓ_eq] at h1 h2
  have h2' : v < W * c := by
    simpa only [← Finset.sum_mul, W] using h2
  have hlt : B xStar yStar < c := by
    rw [hB_yStar, div_lt_iff₀ hw_sum_pos]
    change ∑ i, w i * (Φ xStar i) < c * W
    linarith [h1, h2', huv]
  exact not_lt.mpr hxStar_ge hlt

/-! ### Contraction ball and rectangular polar attainment -/

section Contractions

variable {E₁ E₂ : Type*} [Fintype E₁] [DecidableEq E₁] [Fintype E₂]

private theorem continuous_sum_aux {X A ι : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] (s : Finset ι) (f : ι → X → A)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd : Continuous (fun x => f a x + ∑ i ∈ s, f i x) := h1.add h2
    simpa only [Finset.sum_insert ha] using hadd

private theorem star_mulVec_dotProduct_mulVec {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M₁ : Matrix β α ℂ) (M₂ : Matrix β γ ℂ) (u : α → ℂ) (v : γ → ℂ) :
    star (M₁ *ᵥ u) ⬝ᵥ (M₂ *ᵥ v) = star u ⬝ᵥ ((M₁ᴴ * M₂) *ᵥ v) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Matrix.mul_apply, conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  let e : (β × γ × α) ≃ (α × γ × β) :=
    { toFun := fun ⟨b, g, a⟩ => ⟨a, g, b⟩
      invFun := fun ⟨a, g, b⟩ => ⟨b, g, a⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hsw := e.sum_comp fun t =>
    star (u t.1) * (star (M₁ t.2.2 t.1) * M₂ t.2.2 t.2.1 * v t.2.1)
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] at hsw
  rw [← hsw]
  refine sum_congr rfl fun b _ => sum_congr rfl fun g _ => sum_congr rfl fun a _ => by ring

private def ContractionSet (A B : Type*) [DecidableEq A] [Fintype B] :
    Set (Matrix B A ℂ) :=
  { C | (1 - Cᴴ * C).PosSemidef }

private theorem mem_contractionSet_iff (C : Matrix E₂ E₁ ℂ) :
    C ∈ ContractionSet E₁ E₂ ↔
      ∀ x : E₁ → ℂ, ‖WithLp.toLp 2 (C *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
  have hH : (1 - Cᴴ * C).IsHermitian :=
    Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self C)
  have hquad : ∀ x : E₁ → ℂ,
      star x ⬝ᵥ ((1 - Cᴴ * C) *ᵥ x) =
        (((‖WithLp.toLp 2 x‖ ^ 2 - ‖WithLp.toLp 2 (C *ᵥ x)‖ ^ 2 : ℝ) : ℂ)) := by
    intro x
    have hx : star x ⬝ᵥ x = ((‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 x) =
          ((‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 x)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      exact h1
    have hCx : star (C *ᵥ x) ⬝ᵥ (C *ᵥ x) = ((‖WithLp.toLp 2 (C *ᵥ x)‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : inner ℂ (WithLp.toLp 2 (C *ᵥ x)) (WithLp.toLp 2 (C *ᵥ x)) =
          ((‖WithLp.toLp 2 (C *ᵥ x)‖ ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 (C *ᵥ x))
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      exact h1
    have hmul : star x ⬝ᵥ ((Cᴴ * C) *ᵥ x) = star (C *ᵥ x) ⬝ᵥ (C *ᵥ x) :=
      (star_mulVec_dotProduct_mulVec C C x x).symm
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hmul, hx, hCx, Complex.ofReal_sub]
  rw [ContractionSet, Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpsd⟩ x
    have hnn := hpsd x
    rw [hquad x] at hnn
    have hre : 0 ≤ ‖WithLp.toLp 2 x‖ ^ 2 - ‖WithLp.toLp 2 (C *ᵥ x)‖ ^ 2 :=
      (Complex.nonneg_iff.mp hnn).1
    nlinarith [norm_nonneg (WithLp.toLp 2 x), norm_nonneg (WithLp.toLp 2 (C *ᵥ x))]
  · intro hle
    refine ⟨hH, fun x => ?_⟩
    rw [hquad x]
    apply Complex.nonneg_iff.mpr
    refine ⟨?_, rfl⟩
    simp only [Complex.ofReal_re]
    nlinarith [hle x, norm_nonneg (WithLp.toLp 2 x), norm_nonneg (WithLp.toLp 2 (C *ᵥ x))]

omit [Fintype E₁] in
private theorem zero_mem_contractionSet : (0 : Matrix E₂ E₁ ℂ) ∈ ContractionSet E₁ E₂ := by
  rw [ContractionSet, Set.mem_ofPred_eq]
  simpa using (Matrix.PosSemidef.one (n := E₁) (R := ℂ))

omit [Fintype E₁] in
private theorem convex_contractionSet [Finite E₁] : Convex ℝ (ContractionSet E₁ E₂) := by
  have : Fintype E₁ := Fintype.ofFinite E₁
  intro C₁ hC₁ C₂ hC₂ a b ha hb hab
  rw [mem_contractionSet_iff] at hC₁ hC₂ ⊢
  intro x
  have hlin : WithLp.toLp 2 ((a • C₁ + b • C₂) *ᵥ x) =
      a • WithLp.toLp 2 (C₁ *ᵥ x) + b • WithLp.toLp 2 (C₂ *ᵥ x) := by
    ext i
    simp [Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hlin]
  calc
    ‖a • WithLp.toLp 2 (C₁ *ᵥ x) + b • WithLp.toLp 2 (C₂ *ᵥ x)‖
        ≤ ‖a • WithLp.toLp 2 (C₁ *ᵥ x)‖ + ‖b • WithLp.toLp 2 (C₂ *ᵥ x)‖ := norm_add_le _ _
    _ = a * ‖WithLp.toLp 2 (C₁ *ᵥ x)‖ + b * ‖WithLp.toLp 2 (C₂ *ᵥ x)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ‖WithLp.toLp 2 x‖ + b * ‖WithLp.toLp 2 x‖ := by
          gcongr
          · exact hC₁ x
          · exact hC₂ x
    _ = ‖WithLp.toLp 2 x‖ := by rw [← add_mul, hab, one_mul]

omit [Fintype E₁] in
private theorem isCompact_contractionSet [Finite E₁] : IsCompact (ContractionSet E₁ E₂) := by
  have : Fintype E₁ := Fintype.ofFinite E₁
  let box : Set (Matrix E₂ E₁ ℂ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hbox_comp : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hsub : ContractionSet E₁ E₂ ⊆ box := by
    intro C hC i _ j _
    rw [mem_contractionSet_iff] at hC
    have hbasis := hC (Pi.single j (1 : ℂ))
    have hnorm_e : ‖WithLp.toLp 2 (Pi.single j (1 : ℂ) : E₁ → ℂ)‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 (Pi.single j (1 : ℂ) : E₁ → ℂ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single j (1 : ℂ) : E₁ → ℂ))]
    rw [hnorm_e] at hbasis
    have hle : ‖C i j‖ ≤ ‖WithLp.toLp 2 (C *ᵥ Pi.single j (1 : ℂ))‖ := by
      have h1 : ‖C i j‖ = ‖(WithLp.toLp 2 (C *ᵥ Pi.single j (1 : ℂ))).ofLp i‖ := by
        simp [mulVec, dotProduct, Pi.single_apply]
      rw [h1]
      exact PiLp.norm_apply_le _ i
    simpa [Metric.mem_closedBall, dist_zero_right] using le_trans hle hbasis
  have hclosed : IsClosed (ContractionSet E₁ E₂) := by
    have heq : ContractionSet E₁ E₂ =
        ⋂ x : E₁ → ℂ, { C : Matrix E₂ E₁ ℂ |
          ∑ i : E₂, ‖(C *ᵥ x) i‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 } := by
      ext C
      rw [mem_contractionSet_iff, Set.mem_iInter]
      refine forall_congr' fun x => ?_
      rw [Set.mem_ofPred_eq,
        show ∑ i : E₂, ‖(C *ᵥ x) i‖ ^ 2 = ‖WithLp.toLp 2 (C *ᵥ x)‖ ^ 2 from
          (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (C *ᵥ x))).symm]
      exact ⟨fun h => pow_le_pow_left₀ (norm_nonneg _) h 2, fun h => by
        nlinarith [norm_nonneg (WithLp.toLp 2 (C *ᵥ x)), norm_nonneg (WithLp.toLp 2 x)]⟩
    rw [heq]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    refine continuous_sum_aux Finset.univ _ fun i _ => ?_
    have hrow : Continuous (fun C : Matrix E₂ E₁ ℂ => ∑ j : E₁, C i j * x j) :=
      continuous_sum_aux Finset.univ _ fun j _ => by
        have h1 : Continuous (fun C : Matrix E₂ E₁ ℂ => C i j) :=
          (continuous_apply j).comp (continuous_apply i)
        exact h1.mul continuous_const
    exact (continuous_norm.comp hrow).pow 2
  exact hbox_comp.of_isClosed_subset hclosed hsub

omit [Fintype E₁] in
private theorem map_star_mem_contractionSet [Finite E₁] {C : Matrix E₂ E₁ ℂ}
    (hC : C ∈ ContractionSet E₁ E₂) :
    (Matrix.of fun i j => star (C i j)) ∈ ContractionSet E₁ E₂ := by
  have : Fintype E₁ := Fintype.ofFinite E₁
  rw [mem_contractionSet_iff] at hC ⊢
  intro x
  have hx : ‖WithLp.toLp 2 (fun j => star (x j))‖ = ‖WithLp.toLp 2 x‖ := by
    have hsq : ‖WithLp.toLp 2 (fun j => star (x j))‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun j => star (x j))), norm_nonneg (WithLp.toLp 2 x)]
  have hCx : ‖WithLp.toLp 2 ((Matrix.of fun i j => star (C i j)) *ᵥ x)‖ =
      ‖WithLp.toLp 2 (C *ᵥ fun j => star (x j))‖ := by
    have hsq : ‖WithLp.toLp 2 ((Matrix.of fun i j => star (C i j)) *ᵥ x)‖ ^ 2 =
        ‖WithLp.toLp 2 (C *ᵥ fun j => star (x j))‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun i _ => ?_
      have heq : ((Matrix.of fun i j => star (C i j)) *ᵥ x) i =
          star ((C *ᵥ fun j => star (x j)) i) := by
        simp [mulVec, dotProduct, star_sum, star_mul']
      rw [heq, norm_star]
    nlinarith [norm_nonneg (WithLp.toLp 2 ((Matrix.of fun i j => star (C i j)) *ᵥ x)),
      norm_nonneg (WithLp.toLp 2 (C *ᵥ fun j => star (x j)))]
  rw [hCx, ← hx]
  exact hC (fun j => star (x j))

/-- Rectangular polar attainment: for any `A : Matrix E₂ E₁ ℂ`, there exists a contraction
`C ∈ ContractionSet E₁ E₂` such that `(A * Cᵀ).trace.re = A.traceNorm`. -/
private theorem exists_contraction_re_trace_mul_transpose_eq_traceNorm (A : Matrix E₂ E₁ ℂ) :
    ∃ C ∈ ContractionSet E₁ E₂, (A * Cᵀ).trace.re = A.traceNorm := by
  classical
  let Apad : Matrix (E₂ ⊕ E₁) (E₂ ⊕ E₁) ℂ := Matrix.of fun p q =>
    match p, q with
    | Sum.inl i, Sum.inr j => A i j
    | _, _ => 0
  have hAA : Apadᴴ * Apad = Matrix.of fun p q =>
      match p, q with
      | Sum.inr j₁, Sum.inr j₂ => (Aᴴ * A) j₁ j₂
      | _, _ => 0 := by
    ext p q
    cases p <;> cases q <;>
      simp [Apad, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type]
  let S : Matrix E₁ E₁ ℂ := CFC.sqrt (Aᴴ * A)
  have hSpos : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSsq : S * S = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  let Spad : Matrix (E₂ ⊕ E₁) (E₂ ⊕ E₁) ℂ := Matrix.of fun p q =>
    match p, q with
    | Sum.inr j₁, Sum.inr j₂ => S j₁ j₂
    | _, _ => 0
  have hSpad_pos : Spad.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext p q
      cases p <;> cases q
      · simp [Spad, conjTranspose_apply]
      · simp [Spad, conjTranspose_apply]
      · simp [Spad, conjTranspose_apply]
      · simp only [Spad, conjTranspose_apply, of_apply]
        simpa only [conjTranspose_apply] using congrFun (congrFun hSpos.isHermitian.eq _) _
    · have hx : star x ⬝ᵥ (Spad *ᵥ x) =
          star (fun j => x (Sum.inr j)) ⬝ᵥ (S *ᵥ fun j => x (Sum.inr j)) := by
        simp [dotProduct, mulVec, Spad, Fintype.sum_sum_type]
      rw [hx]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSpos).2 _
  have hSpad_sq : Spad * Spad = Apadᴴ * Apad := by
    rw [hAA]
    ext p q
    cases p <;> cases q
    · simp [Spad, Matrix.mul_apply]
    · simp [Spad, Matrix.mul_apply]
    · simp [Spad, Matrix.mul_apply]
    · simp only [Spad, Matrix.mul_apply, Fintype.sum_sum_type, of_apply, mul_zero,
        Finset.sum_const_zero, zero_add]
      simpa only [Matrix.mul_apply] using congrFun (congrFun hSsq _) _
  have hsqrt_pad : CFC.sqrt (Apadᴴ * Apad) = Spad :=
    (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self Apad).nonneg
      hSpad_pos.nonneg).mpr hSpad_sq
  have htn_eq : Apad.traceNorm = A.traceNorm := by
    unfold Matrix.traceNorm
    rw [hsqrt_pad]
    simp [Matrix.trace, Matrix.diag_apply, Spad, Fintype.sum_sum_type, S]
  obtain ⟨U, hU, hUpolar⟩ := Matrix.exists_unitary_polar Apad
  have htr_polar := Matrix.trace_conjTranspose_mul_eq_traceNorm_of_polar Apad U hU hUpolar
  let C₀ : Matrix E₂ E₁ ℂ := Matrix.of fun i j => U (Sum.inl i) (Sum.inr j)
  have hC₀_mem : C₀ ∈ ContractionSet E₁ E₂ := by
    rw [mem_contractionSet_iff]
    intro x
    let xpad : EuclideanSpace ℂ (E₂ ⊕ E₁) := WithLp.toLp 2 fun p =>
      match p with
      | Sum.inl _ => 0
      | Sum.inr j => x j
    have hnorm_U : ‖WithLp.toLp 2 (U *ᵥ xpad.ofLp)‖ = ‖xpad‖ := by
      have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
      have h1 : inner ℂ (WithLp.toLp 2 (U *ᵥ xpad.ofLp)) (WithLp.toLp 2 (U *ᵥ xpad.ofLp)) =
          inner ℂ xpad xpad := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm, dotProduct_comm xpad.ofLp]
        rw [star_mulVec_dotProduct_mulVec U U, hUU, Matrix.one_mulVec]
      have h2 : ‖WithLp.toLp 2 (U *ᵥ xpad.ofLp)‖ ^ 2 = ‖xpad‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), h1]
      nlinarith [norm_nonneg (WithLp.toLp 2 (U *ᵥ xpad.ofLp)), norm_nonneg xpad]
    have hnorm_x : ‖xpad‖ = ‖WithLp.toLp 2 x‖ := by
      have hsq : ‖xpad‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, xpad, Fintype.sum_sum_type]
      nlinarith [norm_nonneg xpad, norm_nonneg (WithLp.toLp 2 x)]
    have hle_sq : ‖WithLp.toLp 2 (C₀ *ᵥ x)‖ ^ 2 ≤ ‖WithLp.toLp 2 (U *ᵥ xpad.ofLp)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hleft : ∑ i : E₂, ‖(C₀ *ᵥ x) i‖ ^ 2 =
          ∑ i : E₂, ‖(U *ᵥ xpad.ofLp) (Sum.inl i)‖ ^ 2 := by
        refine sum_congr rfl fun i _ => ?_
        congr 2
        simp [mulVec, dotProduct, C₀, xpad, Fintype.sum_sum_type]
      rw [← hleft]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith [norm_nonneg (WithLp.toLp 2 (C₀ *ᵥ x)),
      norm_nonneg (WithLp.toLp 2 (U *ᵥ xpad.ofLp)), hnorm_U, hnorm_x]
  let C : Matrix E₂ E₁ ℂ := Matrix.of fun i j => star (C₀ i j)
  refine ⟨C, map_star_mem_contractionSet hC₀_mem, ?_⟩
  have htr_eq : (A * Cᵀ).trace = (Uᴴ * Apad).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
      conjTranspose_apply, C, C₀, Apad, of_apply, Fintype.sum_sum_type, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [htr_eq, htr_polar, Complex.ofReal_re, htn_eq]

end Contractions

/-! ### KSW Stinespring continuity theorem -/

private theorem rootFidelity_pureState_eq_norm_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℂ ι) :
    rootFidelity (pureState u) (pureState v) = ‖inner ℂ u v‖ := by
  let u' : EuclideanSpace ℂ (ι × Unit) := WithLp.toLp 2 fun p => u.ofLp p.1
  let v' : EuclideanSpace ℂ (ι × Unit) := WithLp.toLp 2 fun p => v.ofLp p.1
  have hu' : partialTraceRight (pureState u') = pureState u := by
    ext i j; simp [partialTraceRight_apply, pureState_apply, u']
  have hv' : partialTraceRight (pureState v') = pureState v := by
    ext i j; simp [partialTraceRight_apply, pureState_apply, v']
  rw [← hu', ← hv', ← traceNorm_coefficients_cross u' v']
  have hprod : (coefficients u')ᴴ * coefficients v' =
      Matrix.of fun (_ _ : Unit) => inner ℂ u v := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply, conjTranspose_apply, coefficients, u', v',
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hprod]
  let c : ℂ := inner ℂ u v
  have hD : ((Matrix.of fun (_ _ : Unit) => c)ᴴ * (Matrix.of fun (_ _ : Unit) => c)) =
      diagonal (fun _ : Unit => ((‖c‖ ^ 2 : ℝ) : ℂ)) := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, diagonal_apply_eq,
      Fintype.sum_unique]
    rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hApos : (diagonal (fun _ : Unit => ((‖c‖ : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro _; exact Complex.nonneg_iff.mpr ⟨norm_nonneg c, rfl⟩
  have hsqrt : CFC.sqrt ((Matrix.of fun (_ _ : Unit) => c)ᴴ * (Matrix.of fun (_ _ : Unit) => c)) =
      diagonal (fun _ : Unit => ((‖c‖ : ℝ) : ℂ)) := by
    rw [hD]
    refine (CFC.sqrt_eq_iff _ _ ?_ hApos.nonneg).mpr ?_
    · refine Matrix.nonneg_iff_posSemidef.mpr ?_
      rw [Matrix.posSemidef_diagonal_iff]
      intro _; exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩
    · rw [diagonal_mul_diagonal]
      congr 1; funext _; exact_mod_cast (sq ‖c‖).symm
  unfold Matrix.traceNorm
  rw [hsqrt]
  simp [Matrix.trace, Matrix.diag_apply, c]

private theorem traceNorm_pureState_sub_le_two_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {ε : ℝ}
    (hre : 1 - ε / 2 ≤ (inner ℂ u v).re) :
    (pureState u - pureState v).traceNorm ≤ 2 * Real.sqrt ε := by
  have htd := traceDistance_le_sqrt_one_sub_rootFidelity_sq
    (isDensityMatrix_pureState hu) (isDensityMatrix_pureState hv)
  rw [rootFidelity_pureState_eq_norm_inner u v] at htd
  have htn : (pureState u - pureState v).traceNorm =
      2 * traceDistance (pureState u) (pureState v) := by
    unfold traceDistance; ring
  rw [htn]
  by_cases hε2 : ε ≤ 2
  · have hnorm_ge : 1 - ε / 2 ≤ ‖inner ℂ u v‖ :=
      le_trans hre (Complex.re_le_norm _)
    have h1 : 1 - ‖inner ℂ u v‖ ^ 2 ≤ ε := by
      have hnn : 0 ≤ 1 - ε / 2 := by linarith
      have hsq : (1 - ε / 2) ^ 2 ≤ ‖inner ℂ u v‖ ^ 2 := by nlinarith
      nlinarith [sq_nonneg ε]
    have hsqrt : Real.sqrt (1 - ‖inner ℂ u v‖ ^ 2) ≤ Real.sqrt ε :=
      Real.sqrt_le_sqrt h1
    linarith
  · push Not at hε2
    have hle2 : (pureState u - pureState v).traceNorm ≤ 2 := by
      calc
        (pureState u - pureState v).traceNorm
            = (pureState u + -(pureState v)).traceNorm := by rw [sub_eq_add_neg]
        _ ≤ (pureState u).traceNorm + (-(pureState v)).traceNorm := traceNorm_add_le _ _
        _ = 1 + 1 := by
              rw [traceNorm_neg, traceNorm_of_isDensityMatrix (isDensityMatrix_pureState hu),
                traceNorm_of_isDensityMatrix (isDensityMatrix_pureState hv)]
        _ = 2 := by norm_num
    rw [← htn]
    have hsqrt_ge : 1 ≤ Real.sqrt ε := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith

private theorem nonempty_kraus_of_nonempty {Q B : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Nonempty Q]
    (Φ : QuantumChannel Q B) : Nonempty (Fin Φ.numKraus) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h0 : ∑ a : Fin Φ.numKraus, (Φ.kraus a)ᴴ * Φ.kraus a = 0 := by simp
  rw [Φ.tracePreserving] at h0
  obtain ⟨q⟩ := ‹Nonempty Q›
  have h1 := congrFun (congrFun h0 q) q
  simp at h1

private theorem liftVec_inner_eq_trace {Q B E₁ E₂ : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]
    [Fintype E₁] [Fintype E₂]
    (V₁ : Matrix (B × E₁) Q ℂ) (V₂ : Matrix (B × E₂) Q ℂ)
    (C : Matrix E₂ E₁ ℂ) (ψ : EuclideanSpace ℂ (Q × Q)) :
    let u₁ : EuclideanSpace ℂ ((Q × B) × E₁) :=
      WithLp.toLp 2 fun p => ∑ q : Q, V₁ (p.1.2, p.2) q * ψ.ofLp (p.1.1, q)
    let u₂ : EuclideanSpace ℂ ((Q × B) × E₂) :=
      WithLp.toLp 2 fun p => ∑ q : Q, V₂ (p.1.2, p.2) q * ψ.ofLp (p.1.1, q)
    inner ℂ u₂ (WithLp.toLp 2 (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ C) *ᵥ u₁.ofLp)) =
      (V₂ᴴ * ((1 : Matrix B B ℂ) ⊗ₖ C) * V₁ * partialTraceLeft (pureState ψ)).trace := by
  intro u₁ u₂
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hLHS :
      star u₂.ofLp ⬝ᵥ (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ C) *ᵥ u₁.ofLp) =
        ∑ p : (((Q × B) × (E₂ × E₁)) × (Q × Q)),
          star (V₂ (p.1.1.2, p.1.2.1) p.2.2) * C p.1.2.1 p.1.2.2 *
            V₁ (p.1.1.2, p.1.2.2) p.2.1 *
            (ψ.ofLp (p.1.1.1, p.2.1) * star (ψ.ofLp (p.1.1.1, p.2.2))) := by
    simp only [dotProduct, Pi.star_apply, u₁, u₂, Fintype.sum_prod_type]
    have hmv : ∀ r b e₂,
        (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ C) *ᵥ
            (fun p : (Q × B) × E₁ => ∑ q : Q, V₁ (p.1.2, p.2) q * ψ.ofLp (p.1.1, q)))
          ((r, b), e₂) =
        ∑ e₁ : E₁, C e₂ e₁ * ∑ q₁ : Q, V₁ (b, e₁) q₁ * ψ.ofLp (r, q₁) := fun r b e₂ => by
      simpa only [mulVec, dotProduct] using
        Matrix.one_kronecker_mulVec_apply C
          (fun p : (Q × B) × E₁ => ∑ q : Q, V₁ (p.1.2, p.2) q * ψ.ofLp (p.1.1, q)) ((r, b), e₂)
    simp_rw [hmv]
    refine sum_congr rfl fun r _ => sum_congr rfl fun b _ => sum_congr rfl fun e₂ _ => ?_
    rw [star_sum, Finset.sum_mul]
    calc
      ∑ q₂ : Q, star (V₂ (b, e₂) q₂ * ψ.ofLp (r, q₂)) *
          ∑ e₁ : E₁, C e₂ e₁ * ∑ q₁ : Q, V₁ (b, e₁) q₁ * ψ.ofLp (r, q₁)
          = ∑ q₂ : Q, ∑ e₁ : E₁, ∑ q₁ : Q,
              star (V₂ (b, e₂) q₂) * C e₂ e₁ * V₁ (b, e₁) q₁ *
                (ψ.ofLp (r, q₁) * star (ψ.ofLp (r, q₂))) := by
            refine sum_congr rfl fun q₂ _ => ?_
            rw [Finset.mul_sum]
            refine sum_congr rfl fun e₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine sum_congr rfl fun q₁ _ => by simp only [star_mul']; ring
      _ = ∑ e₁ : E₁, ∑ q₁ : Q, ∑ q₂ : Q,
            star (V₂ (b, e₂) q₂) * C e₂ e₁ * V₁ (b, e₁) q₁ *
              (ψ.ofLp (r, q₁) * star (ψ.ofLp (r, q₂))) := by
            rw [Finset.sum_comm]
            refine sum_congr rfl fun e₁ _ => Finset.sum_comm
  have hRHS :
      (V₂ᴴ * ((1 : Matrix B B ℂ) ⊗ₖ C) * V₁ * partialTraceLeft (pureState ψ)).trace =
        ∑ q₂ : Q, ∑ q₁ : Q, ∑ b : B, ∑ e₂ : E₂, ∑ e₁ : E₁, ∑ r : Q,
          star (V₂ (b, e₂) q₂) * C e₂ e₁ * V₁ (b, e₁) q₁ *
            (ψ.ofLp (r, q₁) * star (ψ.ofLp (r, q₂))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      kroneckerMap_apply, Matrix.one_apply, partialTraceLeft_apply, pureState_apply,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun q₂ _ => sum_congr rfl fun q₁ _ => ?_
    have hinner : ∀ b : B, ∀ e₁ : E₁,
        (∑ b' : B, ∑ e₂ : E₂, star (V₂ (b', e₂) q₂) *
            ((if b' = b then 1 else 0) * C e₂ e₁)) * V₁ (b, e₁) q₁ =
        ∑ e₂ : E₂, star (V₂ (b, e₂) q₂) * C e₂ e₁ * V₁ (b, e₁) q₁ := by
      intro b e₁
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, one_mul, Finset.sum_mul]
      · intro b' _ hb'; simp [hb']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [Finset.sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    simp_rw [hinner, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hLHS, hRHS]
  let e : ((((Q × B) × (E₂ × E₁)) × (Q × Q))) ≃ (Q × Q × B × E₂ × E₁ × Q) :=
    { toFun := fun ⟨⟨⟨r, b⟩, ⟨e₂, e₁⟩⟩, ⟨q₁, q₂⟩⟩ => ⟨q₂, q₁, b, e₂, e₁, r⟩
      invFun := fun ⟨q₂, q₁, b, e₂, e₁, r⟩ => ⟨⟨⟨r, b⟩, ⟨e₂, e₁⟩⟩, ⟨q₁, q₂⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
  have hsw := e.sum_comp fun t : Q × Q × B × E₂ × E₁ × Q =>
    star (V₂ (t.2.2.1, t.2.2.2.1) t.1) * C t.2.2.2.1 t.2.2.2.2.1 *
      V₁ (t.2.2.1, t.2.2.2.2.1) t.2.1 *
      (ψ.ofLp (t.2.2.2.2.2, t.2.1) * star (ψ.ofLp (t.2.2.2.2.2, t.1)))
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] at hsw ⊢
  exact hsw

private theorem traceNorm_coefficients_cross_rect {ι E₁ E₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype E₁] [DecidableEq E₁] [Fintype E₂]
    (u₂ : EuclideanSpace ℂ (ι × E₂)) (u₁ : EuclideanSpace ℂ (ι × E₁)) :
    ((coefficients u₂)ᴴ * coefficients u₁).traceNorm =
      rootFidelity (partialTraceRight (pureState u₂)) (partialTraceRight (pureState u₁)) := by
  classical
  let M : Matrix ι E₂ ℂ := coefficients u₂
  let N : Matrix ι E₁ ℂ := coefficients u₁
  let A : Matrix ι ι ℂ := CFC.sqrt (M * Mᴴ)
  let B : Matrix ι ι ℂ := CFC.sqrt (N * Nᴴ)
  have hA : Aᴴ = A := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hB : Bᴴ = B := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hAsq : A * A = M * Mᴴ :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose M).nonneg
  have hBsq : B * B = N * Nᴴ :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose N).nonneg
  have h₁ : (Mᴴ * N).traceNorm = (A * N).traceNorm := by
    unfold Matrix.traceNorm
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hA, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M Mᴴ, ← hAsq, Matrix.mul_assoc]
  have h₂ : (A * N).traceNorm = (A * B).traceNorm := by
    rw [← traceNorm_conjTranspose (A * N), ← traceNorm_conjTranspose (A * B)]
    unfold Matrix.traceNorm
    simp only [conjTranspose_conjTranspose, conjTranspose_mul, hA, hB, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc N Nᴴ, ← hBsq, Matrix.mul_assoc]
  rw [partialTraceRight_pureState_eq_coefficients, partialTraceRight_pureState_eq_coefficients]
  exact h₁.trans h₂

/-- **Kretschmann–Schlingemann–Werner (KSW) continuity of Stinespring dilation**:
if two quantum channels `Φ₁, Φ₂ : Q → B` satisfy `diamondNormDiff Φ₁ Φ₂ ≤ ε`, then
there exists a quantum channel `R : Fin Φ₁.numKraus → Fin Φ₂.numKraus` such that
`diamondNormDiff (R.comp Φ₁.complementaryChannel) Φ₂.complementaryChannel ≤ 2 * Real.sqrt ε`. -/
theorem exists_complementary_channel_close {Q B : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Nonempty Q]
    (Φ₁ Φ₂ : QuantumChannel Q B) {ε : ℝ}
    (hclose : diamondNormDiff Φ₁ Φ₂ ≤ ε) :
    ∃ R : QuantumChannel (Fin Φ₁.numKraus) (Fin Φ₂.numKraus),
      diamondNormDiff (R.comp Φ₁.complementaryChannel) Φ₂.complementaryChannel ≤
        2 * Real.sqrt ε := by
  let E₁ := Fin Φ₁.numKraus
  let E₂ := Fin Φ₂.numKraus
  have hE₂_ne : Nonempty E₂ := nonempty_kraus_of_nonempty Φ₂
  let V₁ : Matrix (B × E₁) Q ℂ := Φ₁.stinespringIsometry
  let V₂ : Matrix (B × E₂) Q ℂ := Φ₂.stinespringIsometry
  have hV₁ : V₁ᴴ * V₁ = 1 := Φ₁.stinespringIsometry_conjTranspose_mul
  have hV₂ : V₂ᴴ * V₂ = 1 := Φ₂.stinespringIsometry_conjTranspose_mul
  let F : Matrix E₂ E₁ ℂ → Matrix Q Q ℂ → ℝ := fun C ρ =>
    (V₂ᴴ * ((1 : Matrix B B ℂ) ⊗ₖ C) * V₁ * ρ).trace.re
  let liftVec (E : Type) [Fintype E] (V : Matrix (B × E) Q ℂ)
      (ψ : EuclideanSpace ℂ (Q × Q)) : EuclideanSpace ℂ ((Q × B) × E) :=
    WithLp.toLp 2 fun p => ∑ q : Q, V (p.1.2, p.2) q * ψ.ofLp (p.1.1, q)
  have hlift_ptr : ∀ (Φ : QuantumChannel Q B) (ψ : EuclideanSpace ℂ (Q × Q)),
      partialTraceRight (pureState (liftVec (Fin Φ.numKraus) Φ.stinespringIsometry ψ)) =
        (Φ.idTensor Q).apply (pureState ψ) := by
    intro Φ ψ
    ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
    rw [partialTraceRight_apply, apply_idTensor_eq, Matrix.sum_apply]
    refine sum_congr rfl fun a _ => ?_
    simp only [pureState_apply, liftVec, Matrix.mul_apply, conjTranspose_apply,
      kroneckerMap_apply, Matrix.one_apply, stinespringIsometry_apply,
      Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single r₂]
    · simp only [↓reduceIte, one_mul, star_sum, star_mul']
      have hinner : ∀ q₂ : Q,
          (∑ x : Q, ∑ q₁ : Q, ((if r₁ = x then 1 else 0) * Φ.kraus a b₁ q₁) *
            (ψ.ofLp (x, q₁) * star (ψ.ofLp (r₂, q₂)))) * star (Φ.kraus a b₂ q₂) =
          ∑ q₁ : Q, Φ.kraus a b₁ q₁ * ψ.ofLp (r₁, q₁) *
            (star (Φ.kraus a b₂ q₂) * star (ψ.ofLp (r₂, q₂))) := fun q₂ => by
        rw [Finset.sum_eq_single r₁]
        · simp only [↓reduceIte, one_mul, Finset.sum_mul]
          refine sum_congr rfl fun q₁ _ => by ring
        · intro x _ hx; simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [hinner]
      simp only [Finset.mul_sum, Finset.sum_mul]
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hlift_inner : ∀ (C : Matrix E₂ E₁ ℂ) (ψ : EuclideanSpace ℂ (Q × Q)),
      (inner ℂ (liftVec E₂ V₂ ψ)
        (WithLp.toLp 2 (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ C) *ᵥ (liftVec E₁ V₁ ψ).ofLp))).re =
      F C (partialTraceLeft (pureState ψ)) := fun C ψ =>
    congrArg Complex.re (liftVec_inner_eq_trace V₁ V₂ C ψ)
  -- Apply `minimax_exists_ge` to obtain a single contraction `C₀`.
  let L : Set (Matrix Q Q ℂ) := { ρ | IsDensityMatrix ρ }
  have hL_conv : Convex ℝ L := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
    refine ⟨(hρ₁.posSemidef.smul ha).add (hρ₂.posSemidef.smul hb), ?_⟩
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ₁.trace_eq_one,
      hρ₂.trace_eq_one, Complex.real_smul, Complex.real_smul, mul_one, mul_one,
      ← Complex.ofReal_add, hab, Complex.ofReal_one]
  have hminimax_hyp : ∀ ρ ∈ L, ∃ C ∈ ContractionSet E₁ E₂, 1 - ε / 2 ≤ F C ρ := by
    intro ρ hρ
    let S : Matrix Q Q ℂ := CFC.sqrt ρ
    have hSpos : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hSsq : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
    let ψ : EuclideanSpace ℂ (Q × Q) := WithLp.toLp 2 fun p => S p.2 p.1
    have hψ_ptr : partialTraceLeft (pureState ψ) = ρ := by
      ext i j
      rw [partialTraceLeft_apply, ← hSsq, Matrix.mul_apply]
      refine sum_congr rfl fun r _ => ?_
      simp only [pureState_apply, ψ]
      have hSh : star (S j r) = S r j := by
        simpa only [conjTranspose_apply] using congrFun (congrFun hSpos.isHermitian.eq r) j
      rw [hSh]
    have hψ_norm : ‖ψ‖ = 1 := by
      have htr : (pureState ψ).trace = 1 := by
        rw [← trace_partialTraceLeft, hψ_ptr, hρ.trace_eq_one]
      rw [trace_pureState] at htr
      have hre : ‖ψ‖ ^ 2 = 1 := by
        simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re htr
      nlinarith [norm_nonneg ψ]
    let u₁ := liftVec E₁ V₁ ψ
    let u₂ := liftVec E₂ V₂ ψ
    let A : Matrix E₂ E₁ ℂ := (coefficients u₂)ᴴ * coefficients u₁
    obtain ⟨C, hC_mem, hC_tr⟩ := exists_contraction_re_trace_mul_transpose_eq_traceNorm A
    refine ⟨C, hC_mem, ?_⟩
    have hinner_eq :
        inner ℂ u₂ (WithLp.toLp 2 (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ C) *ᵥ u₁.ofLp)) =
        (A * Cᵀ).trace := by
      have hcoeff :
          coefficients (WithLp.toLp 2 (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ C) *ᵥ u₁.ofLp)) =
          coefficients u₁ * Cᵀ := by
        ext ⟨r, b⟩ e₂
        change (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ C) *ᵥ u₁.ofLp) ((r, b), e₂) = _
        rw [Matrix.one_kronecker_mulVec_apply]
        simp only [mulVec, dotProduct, Matrix.mul_apply, coefficients, transpose_apply, mul_comm]
      rw [inner_eq_trace_coefficients, hcoeff, Matrix.mul_assoc]
    have hF_eq : F C ρ = A.traceNorm := by
      rw [← hψ_ptr, ← hlift_inner C ψ, hinner_eq, hC_tr]
    rw [hF_eq]
    have hA_fid : A.traceNorm =
        rootFidelity ((Φ₂.idTensor Q).apply (pureState ψ))
          ((Φ₁.idTensor Q).apply (pureState ψ)) := by
      dsimp only [A, u₁, u₂]
      rw [traceNorm_coefficients_cross_rect, hlift_ptr Φ₂ ψ, hlift_ptr Φ₁ ψ]
    rw [hA_fid]
    have hψ_dm : IsDensityMatrix (pureState ψ) := isDensityMatrix_pureState hψ_norm
    have hFvdG := one_sub_rootFidelity_le_traceDistance
      ((Φ₂.idTensor Q).isDensityMatrix_apply hψ_dm)
      ((Φ₁.idTensor Q).isDensityMatrix_apply hψ_dm)
    have htd_le : traceDistance ((Φ₂.idTensor Q).apply (pureState ψ))
        ((Φ₁.idTensor Q).apply (pureState ψ)) ≤ ε / 2 := by
      unfold traceDistance
      rw [traceNorm_sub_comm]
      have hbd := traceNorm_idTensor_sub_le_diamondNormDiff Q Φ₁ Φ₂ hψ_dm
      linarith
    linarith
  have hF_cont : ∀ ρ, Continuous (fun C => F C ρ) := by
    intro ρ
    refine Complex.continuous_re.comp ?_
    change Continuous (fun C : Matrix E₂ E₁ ℂ =>
      ∑ q : Q, (V₂ᴴ * ((1 : Matrix B B ℂ) ⊗ₖ C) * V₁ * ρ) q q)
    refine continuous_sum_aux Finset.univ _ fun q _ => ?_
    simp only [Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type]
    refine continuous_sum_aux Finset.univ _ fun q₁ _ => ?_
    have h1 : Continuous (fun C : Matrix E₂ E₁ ℂ =>
        ∑ b : B, ∑ e₁ : E₁,
          (∑ b' : B, ∑ e₂ : E₂,
            V₂ᴴ q (b', e₂) * ((1 : Matrix B B ℂ) b' b * C e₂ e₁)) * V₁ (b, e₁) q₁) := by
      refine continuous_sum_aux Finset.univ _ fun b _ =>
        continuous_sum_aux Finset.univ _ fun e₁ _ => ?_
      have h2 : Continuous (fun C : Matrix E₂ E₁ ℂ =>
          ∑ b' : B, ∑ e₂ : E₂,
            V₂ᴴ q (b', e₂) * ((1 : Matrix B B ℂ) b' b * C e₂ e₁)) :=
        continuous_sum_aux Finset.univ _ fun b' _ =>
          continuous_sum_aux Finset.univ _ fun e₂ _ => by
            have hc : Continuous (fun C : Matrix E₂ E₁ ℂ => C e₂ e₁) :=
              (continuous_apply e₁).comp (continuous_apply e₂)
            exact continuous_const.mul (continuous_const.mul hc)
      exact h2.mul continuous_const
    exact h1.mul continuous_const
  obtain ⟨C₀, hC₀_mem, hC₀_ge⟩ :=
    minimax_exists_ge ⟨0, zero_mem_contractionSet⟩ isCompact_contractionSet
      convex_contractionSet hL_conv F hF_cont
      (fun ρ C₁ C₂ => by
        dsimp only [F]
        have hkr : (1 : Matrix B B ℂ) ⊗ₖ (C₁ + C₂) =
            ((1 : Matrix B B ℂ) ⊗ₖ C₁) + ((1 : Matrix B B ℂ) ⊗ₖ C₂) := by
          ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_add]
        rw [hkr, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Complex.add_re])
      (fun ρ a C => by
        dsimp only [F]
        have hkr : (1 : Matrix B B ℂ) ⊗ₖ (a • C) = a • ((1 : Matrix B B ℂ) ⊗ₖ C) := by
          ext ⟨_, _⟩ ⟨_, _⟩; simp [Complex.real_smul]; ring
        rw [hkr, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero])
      (fun C ρ₁ ρ₂ => by
        dsimp only [F]
        rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re])
      (fun C a ρ => by
        dsimp only [F]
        rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero])
      (1 - ε / 2) hminimax_hyp
  -- Dilate `C₀` to an isometry `W : E₁ → E₂ ⊕ E₁` and build the recovery channel `R : E₁ → E₂`.
  have hD_psd : (1 - C₀ᴴ * C₀).PosSemidef := hC₀_mem
  let D₀ : Matrix E₁ E₁ ℂ := CFC.sqrt (1 - C₀ᴴ * C₀)
  have hD₀_psd : D₀.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hD₀_sq : D₀ᴴ * D₀ = 1 - C₀ᴴ * C₀ := by
    rw [hD₀_psd.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hD_psd.nonneg
  let e₀ : E₂ := hE₂_ne.some
  let W : Matrix (E₂ ⊕ E₁) E₁ ℂ := Matrix.of fun p e₁ =>
    match p with
    | Sum.inl e₂ => C₀ e₂ e₁
    | Sum.inr e₁' => D₀ e₁' e₁
  have hW_iso : Wᴴ * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, W, of_apply, Fintype.sum_sum_type]
    have hsum : (∑ e₂ : E₂, star (C₀ e₂ i) * C₀ e₂ j) + (∑ e₁ : E₁, star (D₀ e₁ i) * D₀ e₁ j) =
        (C₀ᴴ * C₀ + D₀ᴴ * D₀) i j := by
      simp [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [hsum, hD₀_sq, add_sub_cancel]
  let ι₁ : Matrix (E₂ ⊕ E₁) E₂ ℂ := Matrix.of fun p e₂ =>
    match p with
    | Sum.inl e₂' => if e₂' = e₂ then 1 else 0
    | Sum.inr _ => 0
  have hι₁_iso : ι₁ᴴ * ι₁ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, ι₁, of_apply, Fintype.sum_sum_type,
      Matrix.one_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro x _ hx; simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- Projection channel `P : E₂ ⊕ E₁ → E₂`: Kraus `0` is `ι₁ᴴ`, Kraus `1 + j` is `|e₀⟩⟨Sum.inr j|`.
  let P : QuantumChannel (E₂ ⊕ E₁) E₂ :=
    { numKraus := Fintype.card E₁ + 1
      kraus := fun idx =>
        if h0 : idx.1 = 0 then ι₁ᴴ
        else
          let j := (Fintype.equivFin E₁).symm ⟨idx.1 - 1, by omega⟩
          Matrix.of fun e₂ p => if e₂ = e₀ ∧ p = Sum.inr j then 1 else 0
      tracePreserving := by
        ext p q
        rw [Matrix.sum_apply, Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.add_sub_cancel]
        have htail : ∑ x : Fin (Fintype.card E₁),
            ((Matrix.of fun e₂ (r : E₂ ⊕ E₁) =>
                if e₂ = e₀ ∧ r = Sum.inr ((Fintype.equivFin E₁).symm x) then (1 : ℂ) else 0)ᴴ *
              Matrix.of fun e₂ (r : E₂ ⊕ E₁) =>
                if e₂ = e₀ ∧ r = Sum.inr ((Fintype.equivFin E₁).symm x) then (1 : ℂ) else 0) p q =
            match p, q with
            | Sum.inr a, Sum.inr b => if a = b then 1 else 0
            | _, _ => 0 := by
          rw [← (Fintype.equivFin E₁).sum_comp]
          simp only [Equiv.symm_apply_apply, Matrix.mul_apply, conjTranspose_apply, of_apply]
          cases p <;> cases q
          · simp
          · simp
          · simp
          · rename_i a b
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single e₀]
              · by_cases hab : a = b <;> simp [hab, eq_comm]
              · intro e₂ _ he₂; simp [he₂]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro x _ hx; simp [Ne.symm hx]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hhead : (ι₁ᴴᴴ * ι₁ᴴ) p q =
            match p, q with
            | Sum.inl a, Sum.inl b => if a = b then 1 else 0
            | _, _ => 0 := by
          rw [conjTranspose_conjTranspose]
          cases p <;> cases q <;>
            simp [Matrix.mul_apply, conjTranspose_apply, ι₁, of_apply]
        rw [hhead, htail]
        cases p <;> cases q <;> simp [Matrix.one_apply] }
  -- Check `P ∘ ofIsometry ι₁ = id E₂`!
  have hP_ι₁ : ∀ X : Matrix E₂ E₂ ℂ, (P.comp (ofIsometry ι₁ hι₁_iso)).apply X = X := by
    intro X
    rw [apply_comp, apply_ofIsometry, apply_eq]
    change ∑ a : Fin (Fintype.card E₁ + 1), P.kraus a * (ι₁ * X * ι₁ᴴ) * (P.kraus a)ᴴ = X
    rw [Fin.sum_univ_succ]
    have h0 : P.kraus 0 * (ι₁ * X * ι₁ᴴ) * (P.kraus 0)ᴴ = X := by
      have hk0 : P.kraus 0 = ι₁ᴴ := by simp [P]
      rw [hk0, conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hι₁_iso,
        Matrix.one_mul, Matrix.mul_assoc, hι₁_iso, Matrix.mul_one]
    have hrest : ∀ x : Fin (Fintype.card E₁),
        P.kraus x.succ * (ι₁ * X * ι₁ᴴ) * (P.kraus x.succ)ᴴ = 0 := by
      intro x
      have hzero : P.kraus x.succ * ι₁ = 0 := by
        ext e₂ e₂'
        simp [P, Matrix.mul_apply, ι₁, of_apply, Fintype.sum_sum_type]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hzero, Matrix.zero_mul, Matrix.zero_mul,
        Matrix.zero_mul]
    simp [h0, hrest]
  let R : QuantumChannel E₁ E₂ := P.comp (ofIsometry W hW_iso)
  refine ⟨R, ?_⟩
  rw [diamondNormDiff_le_iff]
  -- Reduce to pure states on `Q × Q` via spectral decomposition (or directly via `P ∘ tr_B`!).
  -- First prove the bound on every pure state `ψ : Q × Q` with `‖ψ‖ = 1`!
  have hpure_bound : ∀ ψ : EuclideanSpace ℂ (Q × Q), ‖ψ‖ = 1 →
      (((R.comp Φ₁.complementaryChannel).idTensor Q).apply (pureState ψ) -
        (Φ₂.complementaryChannel.idTensor Q).apply (pureState ψ)).traceNorm ≤
        2 * Real.sqrt ε := by
    intro ψ hψ
    let w₁ : EuclideanSpace ℂ ((Q × B) × (E₂ ⊕ E₁)) :=
      WithLp.toLp 2 (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ W) *ᵥ (liftVec E₁ V₁ ψ).ofLp)
    let w₂ : EuclideanSpace ℂ ((Q × B) × (E₂ ⊕ E₁)) :=
      WithLp.toLp 2 (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ ι₁) *ᵥ (liftVec E₂ V₂ ψ).ofLp)
    -- Both `w₁` and `w₂` are unit vectors!
    have hnorm_lift : ∀ (E : Type) [Fintype E] [DecidableEq E] (V : Matrix (B × E) Q ℂ)
        (_ : Vᴴ * V = 1), ‖liftVec E V ψ‖ = 1 := by
      intro E _ _ V hV
      have h1 : inner ℂ (liftVec E V ψ) (liftVec E V ψ) = inner ℂ ψ ψ := by
        have htr := liftVec_inner_eq_trace V V (1 : Matrix E E ℂ) ψ
        simp only [one_kronecker_one, Matrix.one_mulVec, Matrix.mul_one, hV] at htr
        have hEq : WithLp.toLp 2 (liftVec E V ψ).ofLp = liftVec E V ψ := rfl
        rw [hEq] at htr
        rw [htr, Matrix.one_mul, trace_partialTraceLeft, trace_pureState,
          inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
        rfl
      have h2 : ‖liftVec E V ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), h1]
      rw [hψ, one_pow] at h2
      nlinarith [norm_nonneg (liftVec E V ψ)]
    have hnorm_iso : ∀ (E : Type) [Fintype E] [DecidableEq E] (J : Matrix (E₂ ⊕ E₁) E ℂ)
        (_ : Jᴴ * J = 1) (u : EuclideanSpace ℂ ((Q × B) × E)),
        ‖u‖ = 1 → ‖WithLp.toLp 2 (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ J) *ᵥ u.ofLp)‖ = 1 := by
      intro E _ _ J hJ u hu
      have hJJ : ((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ J)ᴴ *
          ((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ J) = 1 := by
        rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hJ,
          one_kronecker_one]
      have h1 : inner ℂ (WithLp.toLp 2 (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ J) *ᵥ u.ofLp))
          (WithLp.toLp 2 (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ J) *ᵥ u.ofLp)) = inner ℂ u u := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm, dotProduct_comm u.ofLp]
        rw [star_mulVec_dotProduct_mulVec, hJJ, Matrix.one_mulVec]
      have h2 : ‖WithLp.toLp 2 (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ J) *ᵥ u.ofLp)‖ ^ 2 =
          ‖u‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), h1]
      rw [hu, one_pow] at h2
      nlinarith [norm_nonneg (WithLp.toLp 2 (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ J) *ᵥ u.ofLp))]
    have hw₁ : ‖w₁‖ = 1 := hnorm_iso E₁ W hW_iso _ (hnorm_lift E₁ V₁ hV₁)
    have hw₂ : ‖w₂‖ = 1 := hnorm_iso E₂ ι₁ hι₁_iso _ (hnorm_lift E₂ V₂ hV₂)
    -- Compute `(inner ℂ w₂ w₁).re = F C₀ (partialTraceLeft (pureState ψ)) ≥ 1 - ε / 2`!
    have hι₁W : ι₁ᴴ * W = C₀ := by
      ext e₂ e₁
      simp only [Matrix.mul_apply, conjTranspose_apply, ι₁, W, of_apply, Fintype.sum_sum_type]
      simp only [star_zero, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single e₂]
      · simp
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hinner_w : (inner ℂ w₂ w₁).re = F C₀ (partialTraceLeft (pureState ψ)) := by
      rw [← hlift_inner C₀ ψ]
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm, dotProduct_comm _ (star (liftVec E₂ V₂ ψ).ofLp)]
      rw [star_mulVec_dotProduct_mulVec, conjTranspose_kronecker, conjTranspose_one,
        ← mul_kronecker_mul, Matrix.one_mul, hι₁W]
    have hre_ge : 1 - ε / 2 ≤ (inner ℂ w₂ w₁).re := by
      rw [hinner_w]
      exact hC₀_ge _ (isDensityMatrix_pureState hψ).partialTraceLeft
    have hpure_tn : (pureState w₁ - pureState w₂).traceNorm ≤ 2 * Real.sqrt ε := by
      rw [traceNorm_sub_comm]
      exact traceNorm_pureState_sub_le_two_sqrt w₂ w₁ hw₂ hw₁ hre_ge
    -- Now apply the channel `Ξ := (P.idTensor Q) ∘ tr_B` (reassociating `(Q × B) × (E₂ ⊕ E₁)`
    -- to `Q × (B × (E₂ ⊕ E₁))`) and use trace-norm contractivity!
    let eAssoc : ((Q × B) × (E₂ ⊕ E₁)) ≃ (Q × (B × (E₂ ⊕ E₁))) :=
      Equiv.prodAssoc Q B (E₂ ⊕ E₁)
    let Ξ : QuantumChannel ((Q × B) × (E₂ ⊕ E₁)) (Q × E₂) :=
      ((P.comp (partialTraceLeftChan B (E₂ ⊕ E₁))).idTensor Q).comp (ofEquiv eAssoc)
    have hΞ_apply : ∀ (Φ : QuantumChannel Q B) (J : Matrix (E₂ ⊕ E₁) (Fin Φ.numKraus) ℂ)
        (hJ : Jᴴ * J = 1),
        Ξ.apply (pureState (WithLp.toLp 2
          (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ J) *ᵥ
            (liftVec (Fin Φ.numKraus) Φ.stinespringIsometry ψ).ofLp))) =
        (((P.comp (ofIsometry J hJ)).comp Φ.complementaryChannel).idTensor Q).apply
          (pureState ψ) := by
      intro Φ J hJ
      -- First check `(ofEquiv eAssoc) (pureState ((1_{QB} ⊗ J) (liftVec ψ)))` equals
      -- `((ofIsometry ((1_B ⊗ J) * V)).idTensor Q) (pureState ψ)`!
      let V := Φ.stinespringIsometry
      let JV : Matrix (B × (E₂ ⊕ E₁)) Q ℂ := ((1 : Matrix B B ℂ) ⊗ₖ J) * V
      have hJV : JVᴴ * JV = 1 := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix B B ℂ) ⊗ₖ J)ᴴ,
          conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hJ,
          one_kronecker_one, Matrix.one_mul, Φ.stinespringIsometry_conjTranspose_mul]
      have hstep1 :
          (ofEquiv eAssoc).apply (pureState (WithLp.toLp 2
            (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ J) *ᵥ (liftVec (Fin Φ.numKraus) V ψ).ofLp))) =
          ((ofIsometry JV hJV).idTensor Q).apply (pureState ψ) := by
        rw [apply_ofEquiv, apply_idTensor_ofIsometry]
        have hconj := densityConj_pureState ((1 : Matrix Q Q ℂ) ⊗ₖ JV) ψ
        simp only [densityConj_apply] at hconj
        rw [hconj]
        have hv : WithLp.toLp 2 (fun p : Q × B × (E₂ ⊕ E₁) =>
            (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ J) *ᵥ
              (liftVec (Fin Φ.numKraus) V ψ).ofLp) (eAssoc.symm p)) =
            (Matrix.toEuclideanLin ((1 : Matrix Q Q ℂ) ⊗ₖ JV)) ψ := by
          ext ⟨r, b, p⟩
          change (((1 : Matrix (Q × B) (Q × B) ℂ) ⊗ₖ J) *ᵥ
              (liftVec (Fin Φ.numKraus) V ψ).ofLp) ((r, b), p) =
            (((1 : Matrix Q Q ℂ) ⊗ₖ JV) *ᵥ ψ.ofLp) (r, (b, p))
          rw [Matrix.one_kronecker_mulVec_apply, Matrix.one_kronecker_mulVec_apply]
          simp only [mulVec, dotProduct, liftVec, JV, Matrix.mul_apply, kroneckerMap_apply,
            Matrix.one_apply, Fintype.sum_prod_type]
          have hJV_entry : ∀ q : Q,
              ∑ b' : B, ∑ e : Fin Φ.numKraus, ((if b = b' then 1 else 0) * J p e) * V (b', e) q =
              ∑ e : Fin Φ.numKraus, J p e * V (b, e) q := fun q => by
            rw [Finset.sum_eq_single b]; · simp
            · intro b' _ hb'; simp [Ne.symm hb']
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          simp_rw [hJV_entry, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun q _ => sum_congr rfl fun e _ => by ring
        rw [← hv]
        ext p q
        simp [reindex_apply, submatrix_apply, pureState_apply]
      -- Now use `partialTraceLeft ((1_B ⊗ J) * X * (1_B ⊗ J)ᴴ) = J * partialTraceLeft X * Jᴴ`!
      have hchan_eq : ∀ X : Matrix (Q × Q) (Q × Q) ℂ,
          ((P.comp (partialTraceLeftChan B (E₂ ⊕ E₁))).idTensor Q).apply
            (((ofIsometry JV hJV).idTensor Q).apply X) =
          (((P.comp (ofIsometry J hJ)).comp Φ.complementaryChannel).idTensor Q).apply X := by
        intro X
        rw [← apply_idTensor_comp]
        -- Show the two underlying channels `Q → E₂` agree on every matrix `M : Q × Q`!
        have hbase : ∀ (M : Matrix Q Q ℂ),
            ((P.comp (partialTraceLeftChan B (E₂ ⊕ E₁))).comp (ofIsometry JV hJV)).apply M =
            ((P.comp (ofIsometry J hJ)).comp Φ.complementaryChannel).apply M := by
          intro M
          simp only [apply_comp, apply_ofIsometry, apply_partialTraceLeftChan,
            apply_complementaryChannel]
          congr 1
          let Y : Matrix (B × Fin Φ.numKraus) (B × Fin Φ.numKraus) ℂ := V * M * Vᴴ
          have hY : JV * M * JVᴴ =
              ((1 : Matrix B B ℂ) ⊗ₖ J) * Y * ((1 : Matrix B B ℂ) ⊗ₖ J)ᴴ := by
            simp only [JV, Y, conjTranspose_mul, Matrix.mul_assoc]
          rw [hY]
          ext p₁ p₂
          simp only [partialTraceLeft_apply, Matrix.mul_apply, conjTranspose_apply,
            kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
          have hstep : ∀ b : B,
              (∑ b₂ : B, ∑ e₂ : Fin Φ.numKraus,
                (∑ b₁ : B, ∑ e₁ : Fin Φ.numKraus,
                  ((if b = b₁ then 1 else 0) * J p₁ e₁) * Y (b₁, e₁) (b₂, e₂)) *
                  star ((if b = b₂ then 1 else 0) * J p₂ e₂)) =
              ∑ e₂ : Fin Φ.numKraus, ∑ e₁ : Fin Φ.numKraus,
                J p₁ e₁ * Y (b, e₁) (b, e₂) * star (J p₂ e₂) := by
            intro b
            rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte, one_mul]
              refine sum_congr rfl fun e₂ _ => ?_
              rw [Finset.sum_eq_single b]
              · simp only [↓reduceIte, one_mul, Finset.sum_mul]
              · intro b₁ _ hb₁; simp [Ne.symm hb₁]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro b₂ _ hb₂; simp [Ne.symm hb₂]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          simp_rw [hstep, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun e₂ _ => ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun e₁ _ => sum_congr rfl fun b _ => ?_
          simp only [Y, V, Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
        -- Lift extensionality `Ψ₁.apply = Ψ₂.apply` to `idTensor Q` via `E_{r₁ r₂} ⊗ M_{r₁ r₂}`!
        have hlifts : ∀ (Ψ₁ Ψ₂ : QuantumChannel Q E₂),
            (∀ M, Ψ₁.apply M = Ψ₂.apply M) →
            (Ψ₁.idTensor Q).apply X = (Ψ₂.idTensor Q).apply X := by
          intro Ψ₁ Ψ₂ hEq
          have hX : X = ∑ r₁ : Q, ∑ r₂ : Q,
              single r₁ r₂ (1 : ℂ) ⊗ₖ Matrix.of fun q₁ q₂ => X (r₁, q₁) (r₂, q₂) := by
            ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
            simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
            rw [Finset.sum_eq_single r₁]
            · rw [Finset.sum_eq_single r₂]
              · simp
              · intro y _ hy; simp [hy]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro x _ hx; simp [hx]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          rw [hX, map_sum, map_sum]
          refine sum_congr rfl fun r₁ _ => ?_
          rw [map_sum, map_sum]
          refine sum_congr rfl fun r₂ _ => ?_
          rw [apply_idTensor_kronecker, apply_idTensor_kronecker, hEq]
        exact hlifts _ _ hbase
      rw [apply_comp, hstep1, hchan_eq]
    have hΞ_w1 : Ξ.apply (pureState w₁) =
        ((R.comp Φ₁.complementaryChannel).idTensor Q).apply (pureState ψ) :=
      hΞ_apply Φ₁ W hW_iso
    have hΞ_w2 : Ξ.apply (pureState w₂) =
        (Φ₂.complementaryChannel.idTensor Q).apply (pureState ψ) := by
      rw [hΞ_apply Φ₂ ι₁ hι₁_iso]
      have hbase : ∀ M : Matrix Q Q ℂ,
          ((P.comp (ofIsometry ι₁ hι₁_iso)).comp Φ₂.complementaryChannel).apply M =
          Φ₂.complementaryChannel.apply M := fun M => by
        rw [apply_comp, hP_ι₁]
      have hX : pureState ψ = ∑ r₁ : Q, ∑ r₂ : Q,
          single r₁ r₂ (1 : ℂ) ⊗ₖ Matrix.of fun q₁ q₂ => (pureState ψ) (r₁, q₁) (r₂, q₂) := by
        ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
        simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
        rw [Finset.sum_eq_single r₁]
        · rw [Finset.sum_eq_single r₂]
          · simp
          · intro y _ hy; simp [hy]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro x _ hx; simp [hx]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hX, map_sum, map_sum]
      refine sum_congr rfl fun r₁ _ => ?_
      rw [map_sum, map_sum]
      refine sum_congr rfl fun r₂ _ => ?_
      rw [apply_idTensor_kronecker, apply_idTensor_kronecker, hbase]
    rw [← hΞ_w1, ← hΞ_w2, ← map_sub]
    have hH : (pureState w₁ - pureState w₂).IsHermitian :=
      (posSemidef_pureState w₁).isHermitian.sub (posSemidef_pureState w₂).isHermitian
    exact le_trans (Ξ.traceNorm_apply_le_of_isHermitian hH) hpure_tn
  -- Extend from pure states to all mixed density matrices `ρ` on `Q × Q` by spectral convex sum!
  intro ρ hρ
  obtain ⟨U, ev, hUU, hspec, hev⟩ := exists_spectral_decomp hρ.posSemidef.isHermitian
  let u : (Q × Q) → EuclideanSpace ℂ (Q × Q) := fun k => WithLp.toLp 2 fun p => U p k
  have hu_norm : ∀ k, ‖u k‖ = 1 := by
    intro k
    have h1 : inner ℂ (u k) (u k) = (Uᴴ * U) k k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Matrix.mul_apply, conjTranspose_apply, u, mul_comm]
    rw [hUU, Matrix.one_apply_eq] at h1
    have h2 : ‖u k‖ ^ 2 = 1 := by
      have hre : (inner ℂ (u k) (u k)).re = 1 := by rw [h1]; exact Complex.one_re
      rw [← hre]
      exact norm_sq_eq_re_inner (𝕜 := ℂ) (u k)
    nlinarith [norm_nonneg (u k)]
  have hρ_decomp : ρ = ∑ k, (ev k) • pureState (u k) := by
    ext p q
    rw [hspec, mul_diagonal_mul_conjTranspose_apply, Matrix.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    simp only [Matrix.smul_apply, Complex.real_smul, pureState_apply, u]
    ring
  have hsum_ev : ∑ k, ev k = 1 := by
    have htr := congrArg Complex.re hρ.trace_eq_one
    rw [hspec, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal,
      Complex.re_sum, Complex.one_re] at htr
    simpa only [Complex.ofReal_re] using htr
  rw [hρ_decomp, map_sum, map_sum, ← Finset.sum_sub_distrib]
  have hlin : ∀ k,
      ((R.comp Φ₁.complementaryChannel).idTensor Q).apply (ev k • pureState (u k)) -
        (Φ₂.complementaryChannel.idTensor Q).apply (ev k • pureState (u k)) =
      ev k • (((R.comp Φ₁.complementaryChannel).idTensor Q).apply (pureState (u k)) -
        (Φ₂.complementaryChannel.idTensor Q).apply (pureState (u k))) := by
    intro k
    have hsmul : ∀ (Ψ : QuantumChannel (Q × Q) (Q × E₂)),
        Ψ.apply (ev k • pureState (u k)) = ev k • Ψ.apply (pureState (u k)) := fun Ψ => by
      change Ψ.apply ((ev k : ℂ) • pureState (u k)) = (ev k : ℂ) • Ψ.apply (pureState (u k))
      exact map_smul Ψ.apply (ev k : ℂ) _
    rw [hsmul, hsmul, smul_sub]
  simp_rw [hlin]
  have hsum_tn : ∀ (s : Finset (Q × Q)) (f : (Q × Q) → Matrix (Q × E₂) (Q × E₂) ℂ),
      (∑ k ∈ s, f k).traceNorm ≤ ∑ k ∈ s, (f k).traceNorm := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (traceNorm_add_le _ _) (add_le_add (le_refl _) ih)
  calc
    (∑ k, ev k • (((R.comp Φ₁.complementaryChannel).idTensor Q).apply (pureState (u k)) -
        (Φ₂.complementaryChannel.idTensor Q).apply (pureState (u k)))).traceNorm
        ≤ ∑ k, (ev k • (((R.comp Φ₁.complementaryChannel).idTensor Q).apply (pureState (u k)) -
            (Φ₂.complementaryChannel.idTensor Q).apply (pureState (u k)))).traceNorm := hsum_tn _ _
    _ = ∑ k, ev k * (((R.comp Φ₁.complementaryChannel).idTensor Q).apply (pureState (u k)) -
            (Φ₂.complementaryChannel.idTensor Q).apply (pureState (u k))).traceNorm := by
          refine sum_congr rfl fun k _ => traceNorm_smul_nonneg (hev hρ.posSemidef k) _
    _ ≤ ∑ k, ev k * (2 * Real.sqrt ε) := by
          refine Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hpure_bound (u k) (hu_norm k)) (hev hρ.posSemidef k)
    _ = 2 * Real.sqrt ε := by rw [← Finset.sum_mul, hsum_ev, one_mul]

/-! ### Privacy from recovery and recovery from privacy -/

/-- **Privacy from approximate invertibility**: if `‖D ∘ Φ - id_Q‖_◇ ≤ ε`, then
there exists a density matrix `σ` on `Fin Φ.numKraus` such that
`‖Φ^c - const(σ)‖_◇ ≤ 2 √ε`. -/
theorem exists_constChan_complementary_close {Q B : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Nonempty Q]
    (Φ : QuantumChannel Q B) (D : QuantumChannel B Q) {ε : ℝ}
    (hrec : diamondNormDiff (D.comp Φ) (QuantumChannel.id Q) ≤ ε) :
    ∃ (σ : Matrix (Fin Φ.numKraus) (Fin Φ.numKraus) ℂ) (hσ : IsDensityMatrix σ),
      diamondNormDiff Φ.complementaryChannel (constChan Q σ hσ) ≤ 2 * Real.sqrt ε := by
  have hcomm : diamondNormDiff (QuantumChannel.id Q) (D.comp Φ) ≤ ε := by
    rwa [diamondNormDiff_comm]
  obtain ⟨R, hR⟩ := exists_complementary_channel_close (QuantumChannel.id Q) (D.comp Φ) hcomm
  obtain ⟨TrD, hTrD_comp⟩ := exists_partialTrace_complementary_comp D Φ
  obtain ⟨ω, hω_dm, hω_eq⟩ := exists_complementary_id_const Q
  let σ : Matrix (Fin Φ.numKraus) (Fin Φ.numKraus) ℂ := (TrD.comp R).apply ω
  have hσ : IsDensityMatrix σ := (TrD.comp R).isDensityMatrix_apply hω_dm
  have hconst : ∀ M : Matrix Q Q ℂ,
      (TrD.comp (R.comp (QuantumChannel.id Q).complementaryChannel)).apply M =
      (constChan Q σ hσ).apply M := by
    intro M
    rw [apply_constChan, apply_comp, apply_comp, ← apply_comp, hω_eq, map_smul]
  refine ⟨σ, hσ, ?_⟩
  have hpost := diamondNormDiff_comp_left_le TrD
    (R.comp (QuantumChannel.id Q).complementaryChannel) (D.comp Φ).complementaryChannel
  rw [diamondNormDiff_congr_left hconst, diamondNormDiff_comm,
    diamondNormDiff_congr_left hTrD_comp, diamondNormDiff_comm] at hpost
  rw [diamondNormDiff_comm]
  exact le_trans hpost hR

/-- **Recovery from privacy**: if `‖Φ - const(σ)‖_◇ ≤ δ`, then there exists a
decoding channel `D : Fin Φ.numKraus → Q` such that `‖D ∘ Φ^c - id_Q‖_◇ ≤ 2 √δ`. -/
theorem exists_decoder_complementary_close {Q B : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Nonempty Q]
    (Φ : QuantumChannel Q B) (σ : Matrix B B ℂ) (hσ : IsDensityMatrix σ)
    {δ : ℝ}
    (hpriv : diamondNormDiff Φ (constChan Q σ hσ) ≤ δ) :
    ∃ D : QuantumChannel (Fin Φ.numKraus) Q,
      diamondNormDiff (D.comp Φ.complementaryChannel) (QuantumChannel.id Q) ≤
        2 * Real.sqrt δ := by
  obtain ⟨R, hR⟩ := exists_complementary_channel_close Φ (constChan Q σ hσ) hpriv
  obtain ⟨TrB, hTrB⟩ := exists_left_inverse_complementary_constChan (ι := Q) σ hσ
  have hTrB_const : ∀ M : Matrix Q Q ℂ,
      (TrB.comp (constChan Q σ hσ).complementaryChannel).apply M =
      (QuantumChannel.id Q).apply M := fun M => by
    rw [hTrB M, apply_id]
  refine ⟨TrB.comp R, ?_⟩
  have hpost := diamondNormDiff_comp_left_le TrB
    (R.comp Φ.complementaryChannel) (constChan Q σ hσ).complementaryChannel
  have hassoc : ∀ M : Matrix Q Q ℂ,
      (TrB.comp (R.comp Φ.complementaryChannel)).apply M =
      ((TrB.comp R).comp Φ.complementaryChannel).apply M := fun M => by
    simp [apply_comp]
  rw [diamondNormDiff_congr_left hassoc, diamondNormDiff_comm,
    diamondNormDiff_congr_left hTrB_const, diamondNormDiff_comm] at hpost
  exact le_trans hpost hR

end Papers.arxiv_2402_18647
