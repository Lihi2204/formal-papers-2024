module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "Discrete Zak Transform and
   Multi-window Gabor Systems on Discrete Periodic Sets", arXiv:2409.03423,
   https://arxiv.org/abs/2409.03423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Periodicity and Measurable Matrix Rank Selection Helpers

Auxiliary measure-theoretic and linear-algebraic lemmas used in Section 3 of Khachiaa
(`arXiv:2409.03423`) to pass between a.e. properties on `[0, 1)` and `ℝ` and to construct
measurable, uniformly bounded nullspace selectors for measurable families of rank-deficient
complex matrices.

## Main declarations

- `ae_real_of_ae_Ico_periodic`: extends a `1`-periodic a.e. predicate from `[0, 1)` to `ℝ`.
- `mulVec_eq_zero_of_rank_eq_ncols`: full column rank implies trivial right nullspace.
- `exists_inj_det_ne_zero_of_rank_eq`: full column rank implies an invertible `m × m` row
  submatrix.
- `exists_measurable_bounded_ker_vec`: constructs a measurable, entrywise `1`-bounded family
  `w : ℝ → (Fin m → ℂ)` in the right kernel of `A : ℝ → Matrix (Fin R) (Fin m) ℂ` that is
  nonzero whenever `(A θ).rank < m`.
-/

@[expose] public section
noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2409_03423

/-- Extending a `1`-periodic a.e. predicate from `[0, 1)` to all of `ℝ` with respect to
Lebesgue measure. -/
theorem ae_real_of_ae_Ico_periodic {P : ℝ → Prop}
    (hper : ∀ (l : ℤ) (θ : ℝ), P (θ + (l : ℝ)) ↔ P θ)
    (hae : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)), P θ) :
    ∀ᵐ (θ : ℝ) ∂(volume : Measure ℝ), P θ := by
  rw [ae_iff] at hae ⊢
  have hsub : {θ : ℝ | ¬ P θ} ⊆
      ⋃ l : ℤ, (fun x : ℝ ↦ x + (l : ℝ)) '' ({x : ℝ | ¬ P x} ∩ Set.Ico (0 : ℝ) 1) := by
    intro θ hθ
    rw [Set.mem_iUnion]
    refine ⟨⌊θ⌋, θ - (⌊θ⌋ : ℝ), ⟨?_, Int.fract_nonneg θ, Int.fract_lt_one θ⟩, sub_add_cancel _ _⟩
    have hiff := hper ⌊θ⌋ (θ - (⌊θ⌋ : ℝ))
    rw [sub_add_cancel] at hiff
    exact fun h ↦ hθ (hiff.mpr h)
  refine measure_mono_null hsub (measure_iUnion_null fun l ↦ ?_)
  have himg : ((fun x : ℝ ↦ x + (l : ℝ)) '' ({x : ℝ | ¬ P x} ∩ Set.Ico (0 : ℝ) 1)) =
      (fun x : ℝ ↦ x + (-(l : ℝ))) ⁻¹' ({x : ℝ | ¬ P x} ∩ Set.Ico (0 : ℝ) 1) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by convert hx using 2; linarith,
      fun hy ↦ ⟨y + (-(l : ℝ)), hy, by ring⟩⟩
  rw [himg, MeasureTheory.measure_preimage_add_right]
  rwa [MeasureTheory.Measure.restrict_apply' measurableSet_Ico] at hae

/-- A complex `R × m` matrix of rank `m` has trivial right nullspace. -/
theorem mulVec_eq_zero_of_rank_eq_ncols {R m : ℕ} (A : Matrix (Fin R) (Fin m) ℂ)
    (hrank : A.rank = m) (v : Fin m → ℂ) (hv : A.mulVec v = 0) : v = 0 := by
  have hrange : Module.finrank ℂ (LinearMap.range A.mulVecLin) = m := by
    have h1 :=
      Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun ℂ (Fin R)) (Pi.basisFun ℂ (Fin m))
    have h2 : Matrix.toLin (Pi.basisFun ℂ (Fin m)) (Pi.basisFun ℂ (Fin R)) A = A.mulVecLin := by
      ext v i; simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h2] at h1
    rw [← h1]
    exact hrank
  have hsum := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hrange, Module.finrank_pi, Fintype.card_fin] at hsum
  have hker0 : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 0 := by omega
  have hker_bot : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
  have hv_mem : v ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hv
  rw [hker_bot, Submodule.mem_bot] at hv_mem
  exact hv_mem

private def pickKerVec {α β : Type*} (cond : α → ℝ → Prop) [∀ a θ, Decidable (cond a θ)]
    (choose : α → ℝ → β) (fallback : ℝ → β) : List α → ℝ → β
  | [], θ => fallback θ
  | a :: as, θ => if cond a θ then choose a θ else pickKerVec cond choose fallback as θ

private lemma rank_eq_finrank_span_rows {R m : ℕ} (M : Matrix (Fin R) (Fin m) ℂ) :
    M.rank = Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun r : Fin R ↦ (fun c : Fin m ↦ M r c))) := by
  classical
  have h1 :=
    Matrix.rank_eq_finrank_range_toLin Mᵀ (Pi.basisFun ℂ (Fin m)) (Pi.basisFun ℂ (Fin R))
  have h2 : Matrix.toLin (Pi.basisFun ℂ (Fin R)) (Pi.basisFun ℂ (Fin m)) Mᵀ = Mᵀ.mulVecLin := by
    ext v i; simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h2] at h1
  have hmem : ∀ v : Fin m → ℂ, v ∈ LinearMap.range Mᵀ.mulVecLin ↔
      ∃ y : Fin R → ℂ, Mᵀ.mulVec y = v := fun _ ↦ Iff.rfl
  have hrange : LinearMap.range Mᵀ.mulVecLin =
      Submodule.span ℂ (Set.range fun r : Fin R ↦ (fun c : Fin m ↦ M r c)) := by
    ext v
    rw [hmem]
    constructor
    · rintro ⟨y, rfl⟩
      have hsum : Mᵀ.mulVec y = ∑ r : Fin R, y r • (fun c : Fin m ↦ M r c) := by
        ext c
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hsum]
      exact sum_mem fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    · intro hv
      refine Submodule.span_induction ?_ ⟨0, by simp⟩
        (fun a b _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩ ↦ ⟨ya + yb, by
          ext c
          have ha := congrFun hya c; have hb := congrFun hyb c
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply] at ha hb ⊢
          rw [← ha, ← hb, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ by ring⟩)
        (fun s a _ ⟨ya, hya⟩ ↦ ⟨s • ya, by
          ext c
          have ha := congrFun hya c
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply,
            smul_eq_mul] at ha ⊢
          rw [← ha, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring⟩) hv
      rintro _ ⟨r, rfl⟩
      refine ⟨Pi.single r 1, ?_⟩
      ext c
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← Matrix.rank_transpose, h1, hrange]

/-- Every `R × m` complex matrix of rank `m` contains an invertible `m × m` row submatrix. -/
theorem exists_inj_det_ne_zero_of_rank_eq {R m : ℕ} (B : Matrix (Fin R) (Fin m) ℂ)
    (hrank : B.rank = m) :
    ∃ I : Fin m ↪ Fin R, (B.submatrix I id).det ≠ 0 := by
  classical
  let rows : Fin R → (Fin m → ℂ) := fun r c ↦ B r c
  have hspan_finrank : Module.finrank ℂ (Submodule.span ℂ (Set.range rows)) = m := by
    rw [← rank_eq_finrank_span_rows]
    exact hrank
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℂ (Set.range rows)
  have hs_fin : s.Finite := Set.Finite.subset (Set.finite_range rows) hs_sub
  have : Fintype s := hs_fin.fintype
  have hs_card_eq : hs_fin.toFinset.card = m := by
    have h1 := finrank_span_set_eq_card hs_li
    rw [hs_span, hspan_finrank] at h1
    simpa using h1.symm
  let e : Fin m ≃ hs_fin.toFinset :=
    (Fintype.equivFinOfCardEq (by simpa using hs_card_eq)).symm
  have hex_r : ∀ i : Fin m, ∃ r : Fin R, rows r = (e i).1 := fun i ↦
    hs_sub (hs_fin.mem_toFinset.mp (e i).2)
  let I_fun : Fin m → Fin R := fun i ↦ (hex_r i).choose
  have hI_spec : ∀ i : Fin m, rows (I_fun i) = (e i).1 := fun i ↦ (hex_r i).choose_spec
  have hI_inj : Function.Injective I_fun := by
    intro i₁ i₂ h12
    have hval : (e i₁).1 = (e i₂).1 := by rw [← hI_spec i₁, ← hI_spec i₂, h12]
    exact e.injective (Subtype.ext hval)
  let I : Fin m ↪ Fin R := ⟨I_fun, hI_inj⟩
  have hM_li : LinearIndependent ℂ (fun i c ↦ (B.submatrix I id) i c) := by
    have hcomp : (fun i c ↦ (B.submatrix I id) i c) =
        (fun x : hs_fin.toFinset ↦ (x : Fin m → ℂ)) ∘ e := by
      ext i c
      simpa [I] using congrFun (hI_spec i) c
    rw [hcomp]
    refine (hs_li.comp (fun x : hs_fin.toFinset ↦ (⟨x.1, hs_fin.mem_toFinset.mp x.2⟩ : s))
      (fun a b h ↦ Subtype.ext (@congrArg s (Fin m → ℂ) _ _ Subtype.val h))).comp e e.injective
  refine ⟨I, fun hdet ↦ ?_⟩
  have hdetT : (B.submatrix I id)ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet
  obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  rw [Fintype.linearIndependent_iff] at hM_li
  have hy_all : ∀ i : Fin m, y i = 0 := hM_li y (by
    ext c
    have hc := congrFun hy0 c
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hc)
  exact hy_ne (funext hy_all)

/-- Measurable, uniformly bounded right-kernel selector for a measurable family of `R × m`
complex matrices `A : ℝ → Matrix (Fin R) (Fin m) ℂ`. At every `θ` with `(A θ).rank < m`, the
selected vector `w θ` is nonzero and satisfies `(A θ).mulVec (w θ) = 0` and `‖w θ c‖ ≤ 1`. -/
theorem exists_measurable_bounded_ker_vec :
    ∀ (R m : ℕ) (A : ℝ → Matrix (Fin R) (Fin m) ℂ),
      (∀ (r : Fin R) (c : Fin m), Measurable fun θ : ℝ ↦ A θ r c) →
      ∃ w : ℝ → (Fin m → ℂ),
        (∀ c : Fin m, Measurable fun θ : ℝ ↦ w θ c) ∧
        (∀ (θ : ℝ) (c : Fin m), ‖w θ c‖ ≤ 1) ∧
        (∀ θ : ℝ, (A θ).mulVec (w θ) = 0) ∧
        (∀ θ : ℝ, (A θ).rank < m → w θ ≠ 0)
  | _, 0, _, _ =>
    ⟨fun _ c ↦ Fin.elim0 c,
      fun c ↦ Fin.elim0 c,
      fun _ c ↦ Fin.elim0 c,
      fun _ ↦ by ext r; simp [Matrix.mulVec, dotProduct],
      fun _ hlt ↦ False.elim (Nat.not_lt_zero _ hlt)⟩
  | R, m + 1, A, hA_meas => by
    classical
    let A' : ℝ → Matrix (Fin R) (Fin m) ℂ := fun θ ↦ (A θ).submatrix id Fin.castSucc
    have hA'_meas : ∀ (r : Fin R) (c : Fin m), Measurable fun θ : ℝ ↦ A' θ r c :=
      fun r c ↦ hA_meas r c.castSucc
    obtain ⟨w', hw'_meas, hw'_bdd, hw'_ker, hw'_rank⟩ :=
      exists_measurable_bounded_ker_vec R m A' hA'_meas
    let M_of (I : Fin m ↪ Fin R) (θ : ℝ) : Matrix (Fin m) (Fin m) ℂ := (A' θ).submatrix I id
    let b_of (I : Fin m ↪ Fin R) (θ : ℝ) : Fin m → ℂ := fun i ↦ A θ (I i) (Fin.last m)
    let x_of (I : Fin m ↪ Fin R) (θ : ℝ) : Fin m → ℂ := (M_of I θ)⁻¹.mulVec (b_of I θ)
    let u_of (I : Fin m ↪ Fin R) (θ : ℝ) : Fin (m + 1) → ℂ := Fin.snoc (x_of I θ) (-1)
    let v_of (I : Fin m ↪ Fin R) (θ : ℝ) : Fin (m + 1) → ℂ :=
      (((1 + ∑ c : Fin (m + 1), ‖u_of I θ c‖)⁻¹ : ℝ) : ℂ) • u_of I θ
    let v_safe (I : Fin m ↪ Fin R) (θ : ℝ) : Fin (m + 1) → ℂ :=
      if (A θ).mulVec (v_of I θ) = 0 then v_of I θ else 0
    have hx_meas : ∀ (I : Fin m ↪ Fin R) (c : Fin m), Measurable fun θ : ℝ ↦ x_of I θ c := by
      intro I c
      dsimp only [x_of]
      simp_rw [Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv',
        Matrix.smul_apply, smul_eq_mul]
      refine Finset.measurable_sum _ fun i _ ↦ Measurable.mul ?_ (hA_meas (I i) (Fin.last m))
      refine Measurable.mul ?_ ?_
      · have hdet_meas : Measurable fun θ : ℝ ↦ (M_of I θ).det := by
          simp_rw [Matrix.det_apply]
          refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul ?_ _
          refine Finset.measurable_prod _ fun k _ ↦ hA'_meas (I (σ k)) k
        exact measurable_inv.comp hdet_meas
      · simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul ?_ _
        refine Finset.measurable_prod _ fun k _ ↦ ?_
        simp only [Matrix.updateRow_apply]
        split_ifs
        · exact measurable_const
        · exact hA'_meas (I (σ k)) k
    have hv_meas : ∀ (I : Fin m ↪ Fin R) (c : Fin (m + 1)),
        Measurable fun θ : ℝ ↦ v_of I θ c := by
      intro I c
      have hu_meas : ∀ c' : Fin (m + 1), Measurable fun θ : ℝ ↦ u_of I θ c' := by
        intro c'
        refine Fin.lastCases ?_ (fun i ↦ ?_) c'
        · simp [u_of]
        · simpa [u_of] using hx_meas I i
      have hden_meas : Measurable fun θ : ℝ ↦ (1 + ∑ c' : Fin (m + 1), ‖u_of I θ c'‖)⁻¹ :=
        (measurable_const.add (Finset.measurable_sum _ fun c' _ ↦
          continuous_norm.measurable.comp (hu_meas c'))).inv
      exact (Complex.measurable_ofReal.comp hden_meas).mul (hu_meas c)
    have hvsafe_meas : ∀ (I : Fin m ↪ Fin R) (c : Fin (m + 1)),
        Measurable fun θ : ℝ ↦ v_safe I θ c := by
      intro I c
      have hker_set : MeasurableSet {θ : ℝ | (A θ).mulVec (v_of I θ) = 0} := by
        have heq : {θ : ℝ | (A θ).mulVec (v_of I θ) = 0} =
            ⋂ r : Fin R, {θ : ℝ | ((A θ).mulVec (v_of I θ)) r = 0} := by
          ext θ; simp [funext_iff]
        rw [heq]
        refine MeasurableSet.iInter fun r ↦ (measurableSet_singleton 0).preimage ?_
        change Measurable fun θ : ℝ ↦ ∑ c' : Fin (m + 1), A θ r c' * v_of I θ c'
        exact Finset.measurable_sum _ fun c' _ ↦ (hA_meas r c').mul (hv_meas I c')
      have hite : (fun θ : ℝ ↦ v_safe I θ c) =
          fun θ : ℝ ↦ if (A θ).mulVec (v_of I θ) = 0 then v_of I θ c else 0 := by
        ext θ; dsimp only [v_safe]; split_ifs <;> rfl
      rw [hite]
      exact Measurable.ite hker_set (hv_meas I c) measurable_const
    have hv_bdd : ∀ (I : Fin m ↪ Fin R) (θ : ℝ) (c : Fin (m + 1)), ‖v_of I θ c‖ ≤ 1 := by
      intro I θ c
      dsimp only [v_of]
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hden_ge : 1 ≤ 1 + ∑ c' : Fin (m + 1), ‖u_of I θ c'‖ :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hden_pos : 0 < 1 + ∑ c' : Fin (m + 1), ‖u_of I θ c'‖ := zero_lt_one.trans_le hden_ge
      rw [abs_of_pos (inv_pos.mpr hden_pos), inv_mul_le_iff₀ hden_pos, mul_one]
      have hle : ‖u_of I θ c‖ ≤ ∑ c' : Fin (m + 1), ‖u_of I θ c'‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ c)
      linarith
    have hvsafe_bdd : ∀ (I : Fin m ↪ Fin R) (θ : ℝ) (c : Fin (m + 1)), ‖v_safe I θ c‖ ≤ 1 := by
      intro I θ c
      dsimp only [v_safe]
      split_ifs
      · exact hv_bdd I θ c
      · simp
    have hvsafe_ker : ∀ (I : Fin m ↪ Fin R) (θ : ℝ), (A θ).mulVec (v_safe I θ) = 0 := by
      intro I θ
      dsimp only [v_safe]
      split_ifs with hker
      · exact hker
      · exact Matrix.mulVec_zero _
    let pick := pickKerVec (fun I θ ↦ (M_of I θ).det ≠ 0) v_safe
      (fun θ ↦ Fin.snoc (α := fun _ ↦ ℂ) (w' θ) 0)
    have hpick_meas : ∀ (Is : List (Fin m ↪ Fin R)) (c : Fin (m + 1)),
        Measurable fun θ : ℝ ↦ pick Is θ c := by
      intro Is
      induction Is with
      | nil =>
        intro c
        refine Fin.lastCases ?_ (fun i ↦ ?_) c
        · dsimp only [pick, pickKerVec]; simp
        · dsimp only [pick, pickKerVec]; simpa using hw'_meas i
      | cons I Is ih =>
        intro c
        have hdet_meas : Measurable fun θ : ℝ ↦ (M_of I θ).det := by
          simp_rw [Matrix.det_apply]
          refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul ?_ _
          refine Finset.measurable_prod _ fun k _ ↦ hA'_meas (I (σ k)) k
        have hset : MeasurableSet {θ : ℝ | (M_of I θ).det ≠ 0} :=
          (measurableSet_singleton 0).preimage hdet_meas |>.compl
        have hite : (fun θ : ℝ ↦ pick (I :: Is) θ c) =
            fun θ : ℝ ↦ if (M_of I θ).det ≠ 0 then v_safe I θ c else pick Is θ c := by
          ext θ; dsimp only [pick, pickKerVec]; split_ifs <;> rfl
        rw [hite]
        exact Measurable.ite hset (hvsafe_meas I c) (ih c)
    have hpick_bdd : ∀ (Is : List (Fin m ↪ Fin R)) (θ : ℝ) (c : Fin (m + 1)),
        ‖pick Is θ c‖ ≤ 1 := by
      intro Is
      induction Is with
      | nil =>
        intro θ c
        refine Fin.lastCases ?_ (fun i ↦ ?_) c
        · dsimp only [pick, pickKerVec]; simp
        · dsimp only [pick, pickKerVec]; simpa using hw'_bdd θ i
      | cons I Is ih =>
        intro θ c
        dsimp only [pick, pickKerVec]
        split_ifs
        · exact hvsafe_bdd I θ c
        · exact ih θ c
    have hsnoc_ker : ∀ θ : ℝ, (A θ).mulVec (Fin.snoc (α := fun _ ↦ ℂ) (w' θ) 0) = 0 := by
      intro θ
      ext r
      have hr := congrFun (hw'_ker θ) r
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, mul_zero, add_zero, A', Matrix.submatrix_apply, id_eq] at hr ⊢
      exact hr
    have hpick_ker : ∀ (Is : List (Fin m ↪ Fin R)) (θ : ℝ), (A θ).mulVec (pick Is θ) = 0 := by
      intro Is
      induction Is with
      | nil => intro θ; exact hsnoc_ker θ
      | cons I Is ih =>
        intro θ
        dsimp only [pick, pickKerVec]
        split_ifs
        · exact hvsafe_ker I θ
        · exact ih θ
    let w : ℝ → (Fin (m + 1) → ℂ) := fun θ ↦
      if w' θ ≠ 0 then Fin.snoc (α := fun _ ↦ ℂ) (w' θ) 0 else pick Finset.univ.toList θ
    have hw_meas : ∀ c : Fin (m + 1), Measurable fun θ : ℝ ↦ w θ c := by
      intro c
      have hset : MeasurableSet {θ : ℝ | w' θ ≠ 0} := by
        have heq : {θ : ℝ | w' θ = 0} = ⋂ i : Fin m, {θ : ℝ | w' θ i = 0} := by
          ext θ; simp [funext_iff]
        have hzero_meas : MeasurableSet {θ : ℝ | w' θ = 0} := by
          rw [heq]
          exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton 0).preimage (hw'_meas i)
        exact hzero_meas.compl
      have hsnoc_meas : Measurable fun θ : ℝ ↦ Fin.snoc (α := fun _ ↦ ℂ) (w' θ) 0 c := by
        refine Fin.lastCases ?_ (fun i ↦ ?_) c
        · simp
        · simpa using hw'_meas i
      have hite : (fun θ : ℝ ↦ w θ c) =
          fun θ : ℝ ↦ if w' θ ≠ 0 then Fin.snoc (α := fun _ ↦ ℂ) (w' θ) 0 c
            else pick Finset.univ.toList θ c := by
        ext θ; dsimp only [w]; split_ifs <;> rfl
      rw [hite]
      exact Measurable.ite hset hsnoc_meas (hpick_meas Finset.univ.toList c)
    have hw_bdd : ∀ (θ : ℝ) (c : Fin (m + 1)), ‖w θ c‖ ≤ 1 := by
      intro θ c
      dsimp only [w]
      split_ifs
      · refine Fin.lastCases ?_ (fun i ↦ ?_) c
        · simp
        · simpa using hw'_bdd θ i
      · exact hpick_bdd Finset.univ.toList θ c
    have hv_spec : ∀ (I : Fin m ↪ Fin R) (θ : ℝ),
        (A θ).rank < m + 1 → (M_of I θ).det ≠ 0 →
          (A θ).mulVec (v_of I θ) = 0 ∧ v_of I θ ≠ 0 := by
      intro I θ hrank_lt hdet_ne
      have hrank_le : (A' θ).rank ≤ m := by simpa using Matrix.rank_le_card_width (A' θ)
      have hM_mul : (M_of I θ).mulVec (x_of I θ) = b_of I θ := by
        dsimp only [x_of]
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv (M_of I θ) (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mulVec]
      let rows : Fin m → (Fin m → ℂ) := fun i c ↦ M_of I θ i c
      have hM_span : Submodule.span ℂ (Set.range rows) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [Module.finrank_pi]
        have hli : LinearIndependent ℂ rows := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hmulT : (M_of I θ)ᵀ.mulVec g = 0 := by
            ext c
            have hc := congrFun hg c
            simpa [rows, Matrix.mulVec, dotProduct, mul_comm] using hc
          have hdetT : (M_of I θ)ᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet_ne
          have hmul_inv : ((M_of I θ)ᵀ)⁻¹.mulVec ((M_of I θ)ᵀ.mulVec g) = g := by
            rw [Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT), Matrix.one_mulVec]
          rw [hmulT, Matrix.mulVec_zero] at hmul_inv
          exact fun i ↦ congrFun hmul_inv.symm i
        exact (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
      have hA'_rank_eq : (A' θ).rank = m := by
        refine le_antisymm hrank_le ?_
        calc m = (M_of I θ).rank := by
              rw [rank_eq_finrank_span_rows]
              change m = Module.finrank ℂ (Submodule.span ℂ (Set.range rows))
              rw [hM_span, finrank_top, Module.finrank_pi, Fintype.card_fin]
          _ ≤ (A' θ).rank := Matrix.rank_submatrix_le _ I id
      have hA_rank_eq : (A θ).rank = m := by
        refine le_antisymm (Nat.lt_succ_iff.mp hrank_lt) ?_
        calc m = (A' θ).rank := hA'_rank_eq.symm
          _ ≤ (A θ).rank := Matrix.rank_submatrix_le _ id Fin.castSucc
      let π : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
        { toFun := fun row c ↦ row c.castSucc
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let W : Submodule ℂ (Fin (m + 1) → ℂ) :=
        Submodule.span ℂ (Set.range fun r : Fin R ↦ (fun c : Fin (m + 1) ↦ A θ r c))
      let W' : Submodule ℂ (Fin m → ℂ) :=
        Submodule.span ℂ (Set.range fun r : Fin R ↦ (fun c : Fin m ↦ A' θ r c))
      have hW_finrank : Module.finrank ℂ W = m := by
        rw [← rank_eq_finrank_span_rows]
        exact hA_rank_eq
      have hW'_finrank : Module.finrank ℂ W' = m := by
        rw [← rank_eq_finrank_span_rows]
        exact hA'_rank_eq
      have hmap_W : W.map π = W' := by
        dsimp only [W, W']
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      let fπ : W →ₗ[ℂ] W' :=
        { toFun := fun x ↦ ⟨π x.1, hmap_W ▸ Submodule.mem_map_of_mem x.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (π.map_add _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (π.map_smul _ _) }
      have hfπ_surj : Function.Surjective fπ := by
        rintro ⟨y, hy⟩
        rw [← hmap_W, Submodule.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨⟨x, hx⟩, rfl⟩
      have hfπ_inj : Function.Injective fπ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (hW_finrank.trans hW'_finrank.symm)).mpr hfπ_surj
      have hu_ker : (A θ).mulVec (u_of I θ) = 0 := by
        ext r
        have hmem_top : (fun col : Fin m ↦ A' θ r col) ∈ Submodule.span ℂ (Set.range rows) := by
          rw [hM_span]; exact Submodule.mem_top
        obtain ⟨c, hc⟩ : ∃ c : Fin m → ℂ,
            ∑ i : Fin m, c i • rows i = fun col : Fin m ↦ A' θ r col := by
          refine Submodule.span_induction ?_ ⟨0, by ext j; simp⟩
            (fun a b _ _ ⟨ca, hca⟩ ⟨cb, hcb⟩ ↦ ⟨ca + cb, by
              ext j; have ha := congrFun hca j; have hb := congrFun hcb j
              simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
              rw [← ha, ← hb, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring⟩)
            (fun s a _ ⟨ca, hca⟩ ↦ ⟨s • ca, by
              ext j; have hj := congrFun hca j
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
              rw [← hj, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring⟩) hmem_top
          rintro _ ⟨i, rfl⟩
          refine ⟨Pi.single i 1, ?_⟩
          ext col
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        let diff : Fin (m + 1) → ℂ :=
          (fun col : Fin (m + 1) ↦ A θ r col) -
            ∑ i : Fin m, c i • (fun col : Fin (m + 1) ↦ A θ (I i) col)
        have hdiff_W : diff ∈ W :=
          W.sub_mem (Submodule.subset_span ⟨r, rfl⟩)
            (sum_mem fun i _ ↦ W.smul_mem _ (Submodule.subset_span ⟨I i, rfl⟩))
        have hπ_diff : π diff = 0 := by
          ext k
          have hk := congrFun hc k
          simpa [diff, π, rows, M_of, A', sub_eq_zero] using hk.symm
        have hdiff_zero : diff = 0 :=
          congrArg Subtype.val (@hfπ_inj ⟨diff, hdiff_W⟩ ⟨0, W.zero_mem⟩ (Subtype.ext hπ_diff))
        have hlast : A θ r (Fin.last m) = ∑ i : Fin m, c i * b_of I θ i := by
          have hl := congrFun hdiff_zero (Fin.last m)
          simp only [diff, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply, sub_eq_zero] at hl
          exact hl
        have hcast : ∑ k : Fin m, A θ r k.castSucc * x_of I θ k =
            ∑ i : Fin m, c i * b_of I θ i := by
          have h1 : ∀ k : Fin m, A θ r k.castSucc = ∑ i : Fin m, c i * M_of I θ i k := by
            intro k
            have hk := congrFun hc k
            simpa [rows, A', Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk.symm
          simp_rw [h1, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hm := congrFun hM_mul i
          simp only [Matrix.mulVec, dotProduct] at hm
          rw [← hm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, u_of, Fin.snoc_castSucc,
          Fin.snoc_last]
        change ∑ k : Fin m, A θ r k.castSucc * x_of I θ k + A θ r (Fin.last m) * (-1) = 0
        rw [hcast, hlast]
        ring
      have hden_ge : 1 ≤ 1 + ∑ c' : Fin (m + 1), ‖u_of I θ c'‖ :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hden_ne : (((1 + ∑ c' : Fin (m + 1), ‖u_of I θ c'‖)⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (zero_lt_one.trans_le hden_ge).ne')
      refine ⟨?_, ?_⟩
      · dsimp only [v_of]
        rw [Matrix.mulVec_smul, hu_ker, smul_zero]
      · intro hv0
        have hlast := congrFun hv0 (Fin.last m)
        dsimp only [v_of, u_of] at hlast
        simp only [Pi.smul_apply, smul_eq_mul, Fin.snoc_last, mul_neg, mul_one,
          neg_eq_zero, Pi.zero_apply] at hlast
        exact hden_ne hlast
    have hpick_ne : ∀ (Is : List (Fin m ↪ Fin R)) (θ : ℝ),
        (A θ).rank < m + 1 → (∃ I ∈ Is, (M_of I θ).det ≠ 0) → pick Is θ ≠ 0 := by
      intro Is
      induction Is with
      | nil =>
        rintro θ _ ⟨I, hmem, _⟩
        simp at hmem
      | cons I Is ih =>
        intro θ hrank_lt hex
        change (if (M_of I θ).det ≠ 0 then v_safe I θ else pick Is θ) ≠ 0
        split_ifs with hdet
        · obtain ⟨hker, hne⟩ := hv_spec I θ hrank_lt hdet
          dsimp only [v_safe]
          simp [hker, hne]
        · obtain ⟨I', hmem', hdet'⟩ := hex
          rcases List.mem_cons.mp hmem' with rfl | hmem_tail
          · exact False.elim (hdet hdet')
          · exact ih θ hrank_lt ⟨I', hmem_tail, hdet'⟩
    refine ⟨w, hw_meas, hw_bdd, fun θ ↦ ?_, fun θ hrank_lt ↦ ?_⟩
    · dsimp only [w]
      split_ifs
      · exact hsnoc_ker θ
      · exact hpick_ker Finset.univ.toList θ
    · dsimp only [w]
      split_ifs with hw'0
      · intro hsnoc0
        apply hw'0
        ext i
        have hi := congrFun hsnoc0 i.castSucc
        simpa using hi
      · push Not at hw'0
        have hA'_rank : (A' θ).rank = m := by
          refine le_antisymm (by simpa using Matrix.rank_le_card_width (A' θ)) ?_
          by_contra hlt
          push Not at hlt
          exact hw'_rank θ hlt hw'0
        obtain ⟨I, hdet⟩ := exists_inj_det_ne_zero_of_rank_eq (A' θ) hA'_rank
        exact hpick_ne Finset.univ.toList θ hrank_lt
          ⟨I, Finset.mem_toList.mpr (Finset.mem_univ I), hdet⟩

end Papers.arxiv_2409_03423
