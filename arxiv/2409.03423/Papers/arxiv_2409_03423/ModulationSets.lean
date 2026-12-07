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

public import PaperLib.Analysis.InnerProductSpace.ExactSystem
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2409_03423.Defs
public import Papers.arxiv_2409_03423.GaborZak

/-!
# Parseval-Riesz Equivalence and Finite-Set Modulation Characterizations

Formalization of Lemma 7 and the finite-set modulation lemmas (Lemmas 6, 14, 15, and 16)
from Sections 2 and 4 of Najib Khachiaa, *"Discrete Zak Transform and Multi-window Gabor Systems on
Discrete Periodic Sets"* (`arXiv:2409.03423v3`):

- **Lemma 7** (`\label{PRO}`, `isParsevalFrame_iff_orthonormal_iff_norm_eq_one`): for a Parseval
  frame in a complex Hilbert space, being a Riesz basis, being an orthonormal basis, and having
  unit-norm elements are equivalent.
- **Lemma 6** (`\label{lem2.6}`, `characterization_modulate_indicator`): characterization of
  tight-frame and completeness properties of `{e^{2πi m / M} χ_E : m ∈ Fin M}` in `ℓ²(E)` via
  `Mℤ`-congruence to a subset of `{0, …, M - 1}` and the counting bound `∑_{k ∈ ℤ} χ_E(· + kM) ≤ 1`.
- **Lemmas 14, 15, and 16** (`\label{lem4.2}`, `\label{lem4.3}`, `\label{lem4.4}`):
  disjoint-union modulation completeness, tight-frame, and congruence characterizations.
-/

@[expose] public section
noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate lp

namespace Papers.arxiv_2409_03423

private theorem norm_inner_self_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : ‖⟪x, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 4 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow]
  simp
  ring

/-! ### Lemma 7 (`\label{PRO}`): Parseval frames, Riesz bases, and orthonormal bases -/

/-- **Lemma 7** (`khachiaa.tex` Lemma 7 / `\label{PRO}`):
Let `{v_i}_{i ∈ ι}` be a Parseval frame for a complex Hilbert space `H`. Then the following
statements are equivalent:
1. `{v_i}_{i ∈ ι}` is a Riesz basis for `H`.
2. `{v_i}_{i ∈ ι}` is an orthonormal basis for `H` (`Orthonormal ℂ v` with dense linear span).
3. For all `i ∈ ι`, `‖v_i‖ = 1`. -/
theorem isParsevalFrame_iff_orthonormal_iff_norm_eq_one {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {v : ι → H} (hf : InnerProductSpace.IsParsevalFrame ℂ v) :
    ((∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ v A B) ↔
      (Orthonormal ℂ v ∧ Dense (Submodule.span ℂ (Set.range v) : Set H))) ∧
    ((Orthonormal ℂ v ∧ Dense (Submodule.span ℂ (Set.range v) : Set H)) ↔
      ∀ i : ι, ‖v i‖ = 1) := by
  classical
  have hframe : InnerProductSpace.IsHilbertFrame ℂ v 1 1 :=
    InnerProductSpace.isParsevalFrame_iff.mp hf
  have hparseval : ∀ x : H, Summable (fun i : ι ↦ ‖⟪v i, x⟫_ℂ‖ ^ 2) ∧
      (∑' i : ι, ‖⟪v i, x⟫_ℂ‖ ^ 2) = ‖x‖ ^ 2 := by
    intro x
    obtain ⟨_, _, hx⟩ := InnerProductSpace.isHilbertFrame_iff.mp hframe
    obtain ⟨hs, hle1, hle2⟩ := hx x
    exact ⟨hs, le_antisymm (by simpa using hle2) (by simpa using hle1)⟩
  have h23 : (Orthonormal ℂ v ∧ Dense (Submodule.span ℂ (Set.range v) : Set H)) ↔
      ∀ i : ι, ‖v i‖ = 1 := by
    refine ⟨fun ⟨horth, _⟩ i ↦ horth.1 i, fun hnorm ↦ ⟨⟨hnorm, fun i j hij ↦ ?_⟩,
      hframe.dense_span_range⟩⟩
    have hsub : ({j, i} : Finset ι).sum (fun r ↦ ‖⟪v r, v j⟫_ℂ‖ ^ 2) ≤ ‖v j‖ ^ 2 := by
      rw [← (hparseval (v j)).2]
      exact (hparseval (v j)).1.sum_le_tsum {j, i} (fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_pair hij.symm, norm_inner_self_sq, hnorm j] at hsub
    have hi0 : ‖⟪v i, v j⟫_ℂ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖⟪v i, v j⟫_ℂ‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
  have h13 : (∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ v A B) → ∀ i : ι, ‖v i‖ = 1 := by
    rintro ⟨A, B, hb⟩ i
    set S := hframe.isBesselFamily.frameCLM
    have hS_id : ∀ x : H, S x = x := by
      intro x
      have hre : RCLike.re ⟪S x, x⟫_ℂ = ‖x‖ ^ 2 := by
        rw [hframe.isBesselFamily.re_inner_frameCLM_self, (hparseval x).2]
      have hnormS : ‖S x‖ ≤ ‖x‖ := by
        calc ‖S x‖ ≤ ‖S‖ * ‖x‖ := S.le_opNorm x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hframe.isBesselFamily.norm_frameCLM_le
            (norm_nonneg x)
          _ = ‖x‖ := one_mul _
      have hdiff_sq : ‖S x - x‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq (𝕜 := ℂ), hre]
        nlinarith [pow_le_pow_left₀ (norm_nonneg (S x)) hnormS 2]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm hdiff_sq (sq_nonneg _))))
    have hSb : hb.isHilbertFrame.isBesselFamily.frameCLM (v i) = S (v i) := by
      refine ext_inner_right ℂ fun y ↦ ?_
      rw [InnerProductSpace.IsBesselFamily.inner_frameCLM_left,
        InnerProductSpace.IsBesselFamily.inner_frameCLM_left]
      congr 1 <;> ext j <;> simp [InnerProductSpace.IsBesselFamily.analysisCLM_apply]
    have hdual_eq : hb.isHilbertFrame.dualFamily i = v i := by
      rw [InnerProductSpace.IsHilbertFrame.dualFamily_apply]
      nth_rw 1 [← hS_id (v i), ← hSb]
      exact hb.isHilbertFrame.frameEquiv_symm_frameCLM (v i)
    have hinner1 : ⟪v i, v i⟫_ℂ = 1 := by
      have hbio := hb.dualFamily_inner_eq_ite i i
      rw [hdual_eq] at hbio
      simpa using hbio
    have hsq1 : (‖v i‖ : ℂ) ^ 2 = 1 := by
      simpa [inner_self_eq_norm_sq_to_K] using hinner1
    have hsq1_real : ‖v i‖ ^ 2 = 1 := by exact_mod_cast hsq1
    nlinarith [norm_nonneg (v i)]
  have h12 : (∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ v A B) ↔
      (Orthonormal ℂ v ∧ Dense (Submodule.span ℂ (Set.range v) : Set H)) :=
    ⟨fun h ↦ h23.mpr (h13 h), fun ⟨horth, hdense⟩ ↦
      ⟨1, 1, InnerProductSpace.isRieszBasis_iff.mpr ⟨horth.isRieszSequence, hdense⟩⟩⟩
  exact ⟨h12, h23⟩

/-! ### Lemma 6 (`\label{lem2.6}`): Modulation systems on finite subsets of `ℤ` -/

/-- Indicator vector `χ_E ∈ ℓ²(E)` for a finite subset `E ⊆ ℤ`. -/
def indicatorSubspace {E : Set ℤ} (hE : E.Finite) : l2Subspace E :=
  ⟨finsetToLp hE.toFinset 1, finsetToLp_mem_l2Subspace (fun _ hj ↦ hE.mem_toFinset.mp hj) 1⟩

@[simp] theorem indicatorSubspace_apply {E : Set ℤ} (hE : E.Finite) [DecidablePred (· ∈ E)]
    (j : ℤ) :
    (indicatorSubspace hE : lp (fun _ : ℤ ↦ ℂ) 2) j = if j ∈ E then 1 else 0 := by
  simp [indicatorSubspace]

/-- **Lemma 6** (`khachiaa.tex` Lemma 6 / `\label{lem2.6}`):
Let `M > 0` and let `E ⊆ ℤ` be finite. Then the following four conditions are equivalent:
1. `{e^{2πi m/M} χ_E : m ∈ Fin M}` is a tight frame for `ℓ²(E)` with frame bound `M`.
2. `{e^{2πi m/M} χ_E : m ∈ Fin M}` is complete in `ℓ²(E)`.
3. `E` is `Mℤ`-congruent to a subset of `{0, …, M - 1}`.
4. For every `j : ℤ`, `∑' k : ℤ, χ_E(j + kM) ≤ 1`. -/
theorem characterization_modulate_indicator {M : ℕ} (hM : 0 < M) {E : Set ℤ} (hE : E.Finite)
    [DecidablePred (· ∈ E)] :
    let fam : Fin M → l2Subspace E :=
      fun m ↦ modulateSubspace M E (m : ℤ) (indicatorSubspace hE)
    (InnerProductSpace.IsTightFrame ℂ fam (M : ℝ) ↔
      InnerProductSpace.IsCompleteFamily ℂ fam) ∧
    (InnerProductSpace.IsCompleteFamily ℂ fam ↔
      ∃ B ⊆ Set.Ico (0 : ℤ) M, IsCongruentMod M E B) ∧
    ((∃ B ⊆ Set.Ico (0 : ℤ) M, IsCongruentMod M E B) ↔
      ∀ j : ℤ, (∑' k : ℤ, if j + k * (M : ℤ) ∈ E then (1 : ℕ) else 0) ≤ 1) := by
  classical
  intro fam
  have hM0 : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hMpos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM
  have h12 : InnerProductSpace.IsTightFrame ℂ fam (M : ℝ) →
      InnerProductSpace.IsCompleteFamily ℂ fam :=
    fun htf ↦ InnerProductSpace.isCompleteFamily_iff.mpr
      (InnerProductSpace.isTightFrame_iff.mp htf).dense_span_range
  have h24 : InnerProductSpace.IsCompleteFamily ℂ fam →
      ∀ j : ℤ, (∑' k : ℤ, if j + k * (M : ℤ) ∈ E then (1 : ℕ) else 0) ≤ 1 := by
    intro hcomp j
    by_contra hgt
    push Not at hgt
    have hfin : {k : ℤ | j + k * (M : ℤ) ∈ E}.Finite :=
      hE.preimage fun k₁ _ k₂ _ hk ↦ mul_right_cancel₀ hM0 (by linarith)
    have htsum_eq : (∑' k : ℤ, if j + k * (M : ℤ) ∈ E then (1 : ℕ) else 0) =
        hfin.toFinset.card := by
      rw [tsum_eq_sum (s := hfin.toFinset)]
      · rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkE : j + k * (M : ℤ) ∈ E := hfin.mem_toFinset.mp hk
        simp [hkE]
      · intro k hk
        have hnk : j + k * (M : ℤ) ∉ E := fun h ↦ hk (hfin.mem_toFinset.mpr h)
        simp [hnk]
    rw [htsum_eq] at hgt
    obtain ⟨k₁, hk₁, k₂, hk₂, hk₁₂⟩ := Finset.one_lt_card.mp hgt
    rw [hfin.mem_toFinset] at hk₁ hk₂
    let x₁ : ℤ := j + k₁ * (M : ℤ)
    let x₂ : ℤ := j + k₂ * (M : ℤ)
    have hx₁E : x₁ ∈ E := hk₁
    have hx₂E : x₂ ∈ E := hk₂
    have hx₁₂ : x₁ ≠ x₂ :=
      fun h ↦ hk₁₂ (mul_right_cancel₀ hM0 (by dsimp only [x₁, x₂] at h; linarith))
    let f_lp : lp (fun _ : ℤ ↦ ℂ) 2 :=
      finsetToLp {x₁, x₂} (fun z ↦ if z = x₁ then (1 : ℂ) else -1)
    have hf_mem : f_lp ∈ l2Subspace E := by
      refine finsetToLp_mem_l2Subspace (fun z hz ↦ ?_) _
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx₁E
      · rw [Finset.mem_singleton] at hz'; subst hz'; exact hx₂E
    let f : l2Subspace E := ⟨f_lp, hf_mem⟩
    have hf_ne : f ≠ 0 := by
      intro hf0
      have h0 : f_lp x₁ = 0 := congrArg (fun u : l2Subspace E ↦ u.1 x₁) hf0
      simp [f_lp] at h0
    have horth : ∀ m : Fin M, ⟪fam m, f⟫_ℂ = 0 := by
      intro m
      change ⟪modulateOp M (m : ℤ) (indicatorSubspace hE).1, f_lp⟫_ℂ = 0
      rw [lp.inner_eq_tsum, tsum_eq_sum (s := {x₁, x₂})]
      · rw [Finset.sum_pair hx₁₂]
        have hx₁_mod : (x₁ : ℝ) = (j : ℝ) + (k₁ : ℝ) * (M : ℝ) := by
          dsimp only [x₁]; push_cast; ring
        have hx₂_mod : (x₂ : ℝ) = (j : ℝ) + (k₂ : ℝ) * (M : ℝ) := by
          dsimp only [x₂]; push_cast; ring
        have harg₁ : ((m : ℤ) : ℝ) * (x₁ : ℝ) / (M : ℝ) =
            ((m : ℤ) : ℝ) * (j : ℝ) / (M : ℝ) + (((m : ℤ) * k₁ : ℤ) : ℝ) := by
          rw [hx₁_mod]; field_simp [show (M : ℝ) ≠ 0 by positivity]; push_cast; ring
        have harg₂ : ((m : ℤ) : ℝ) * (x₂ : ℝ) / (M : ℝ) =
            ((m : ℤ) : ℝ) * (j : ℝ) / (M : ℝ) + (((m : ℤ) * k₂ : ℤ) : ℝ) := by
          rw [hx₂_mod]; field_simp [show (M : ℝ) ≠ 0 by positivity]; push_cast; ring
        simp only [modulateOp_apply, indicatorSubspace_apply, f_lp, finsetToLp_apply,
          Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte,
          hx₁E, hx₂E, hx₁₂.symm, mul_one, mul_neg, RCLike.inner_apply']
        rw [harg₁, harg₂, unitExp_add_int, unitExp_add_int]
        ring
      · intro z hz
        have hnz : z ∉ ({x₁, x₂} : Finset ℤ) := by simpa using hz
        simp [f_lp, hnz]
    exact hf_ne ((InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero.mp hcomp) f horth)
  have h34 : (∃ B ⊆ Set.Ico (0 : ℤ) M, IsCongruentMod M E B) ↔
      ∀ j : ℤ, (∑' k : ℤ, if j + k * (M : ℤ) ∈ E then (1 : ℕ) else 0) ≤ 1 := by
    rw [isCongruentMod_subset_Ico_iff hM E]
    refine ⟨fun hinj j ↦ ?_, fun hbound a ha b hb hmod ↦ ?_⟩
    · have hfin : {k : ℤ | j + k * (M : ℤ) ∈ E}.Finite :=
        hE.preimage fun k₁ _ k₂ _ hk ↦ mul_right_cancel₀ hM0 (by linarith)
      have htsum_eq : (∑' k : ℤ, if j + k * (M : ℤ) ∈ E then (1 : ℕ) else 0) =
          hfin.toFinset.card := by
        rw [tsum_eq_sum (s := hfin.toFinset)]
        · rw [Finset.card_eq_sum_ones]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkE : j + k * (M : ℤ) ∈ E := hfin.mem_toFinset.mp hk
          simp [hkE]
        · intro k hk
          have hnk : j + k * (M : ℤ) ∉ E := fun h ↦ hk (hfin.mem_toFinset.mpr h)
          simp [hnk]
      rw [htsum_eq]
      refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
      rw [hfin.mem_toFinset] at hk₁ hk₂
      have heq : j + k₁ * (M : ℤ) = j + k₂ * (M : ℤ) := hinj _ hk₁ _ hk₂ (by simp)
      exact mul_right_cancel₀ hM0 (by linarith)
    · have hdvd : (M : ℤ) ∣ b - a :=
        Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
      obtain ⟨k, hk⟩ := hdvd
      have hb_eq : a + k * (M : ℤ) = b := by linarith
      have hfin : {n : ℤ | a + n * (M : ℤ) ∈ E}.Finite :=
        hE.preimage fun n₁ _ n₂ _ hn ↦ mul_right_cancel₀ hM0 (by linarith)
      have hcard1 := hbound a
      rw [tsum_eq_sum (s := hfin.toFinset)] at hcard1
      · have hcard2 : hfin.toFinset.card ≤ 1 := by
          rw [Finset.card_eq_sum_ones]
          refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans_le hcard1
          have hnE : a + n * (M : ℤ) ∈ E := hfin.mem_toFinset.mp hn
          simp [hnE]
        have hk_mem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr (by
          dsimp only [Set.mem_ofPred_eq]; rw [hb_eq]; exact hb)
        have h0_mem : (0 : ℤ) ∈ hfin.toFinset := hfin.mem_toFinset.mpr (by simpa using ha)
        have hk0 : k = 0 := Finset.card_le_one.mp hcard2 k hk_mem 0 h0_mem
        subst hk0; linarith
      · intro n hn
        have hnn : a + n * (M : ℤ) ∉ E := fun h ↦ hn (hfin.mem_toFinset.mpr h)
        simp [hnn]
  have h31 : (∃ B ⊆ Set.Ico (0 : ℤ) M, IsCongruentMod M E B) →
      InnerProductSpace.IsTightFrame ℂ fam (M : ℝ) := by
    rintro ⟨B, hB_sub, P, hP_disj, hP_union, hQ_disj, hQ_union⟩
    have hrem_inj : ∀ a ∈ E, ∀ b ∈ E, a % (M : ℤ) = b % (M : ℤ) → a = b :=
      (isCongruentMod_subset_Ico_iff hM E).mp ⟨B, hB_sub, P, hP_disj, hP_union, hQ_disj, hQ_union⟩
    let rem : ℤ → Fin M := fun x ↦ ⟨(x % (M : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos x hMpos
      have h2 := Int.emod_nonneg x hM0
      omega⟩
    have hrem_eq : ∀ x : ℤ, (rem x : ℤ) = x % (M : ℤ) := fun x ↦
      Int.toNat_of_nonneg (Int.emod_nonneg x hM0)
    let F : Finset (Fin M) := hE.toFinset.image rem
    have hrem_inj_on : Set.InjOn rem (hE.toFinset : Set ℤ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, hE.mem_toFinset] at ha hb
      refine hrem_inj a ha b hb ?_
      have hval : (a % (M : ℤ)).toNat = (b % (M : ℤ)).toNat := congrArg Fin.val hab
      rw [← hrem_eq a, ← hrem_eq b]
      exact congrArg Nat.cast hval
    let φ : {x : ℤ // x ∈ hE.toFinset} ≃ {r : Fin M // r ∈ F} :=
      Equiv.ofBijective (fun x ↦ ⟨rem x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun x y hxy ↦ Subtype.ext (hrem_inj_on x.2 y.2 (congrArg Subtype.val hxy)),
         fun ⟨r, hr⟩ ↦ by
           obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
           exact ⟨⟨x, hx⟩, rfl⟩⟩
    rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff]
    refine ⟨by positivity, le_rfl, fun f ↦ ?_⟩
    let c_fin : Fin M → ℂ := fun r ↦
      if hr : r ∈ F then f.1 (φ.symm ⟨r, hr⟩).1 else 0
    have hsum_inner : ∀ m : Fin M,
        ⟪fam m, f⟫_ℂ =
          star (∑ r : Fin M, star (c_fin r) *
            unitExp (((m : ℤ) : ℝ) * ((r : ℤ) : ℝ) / (M : ℝ))) := by
      intro m
      change ⟪modulateOp M (m : ℤ) (indicatorSubspace hE).1, f.1⟫_ℂ = _
      rw [lp.inner_eq_tsum, tsum_eq_sum (s := hE.toFinset)]
      · symm
        rw [star_sum]
        refine (Finset.sum_subset (Finset.subset_univ F)
          fun r _ hrF ↦ by simp [c_fin, hrF]).symm.trans ?_
        refine Finset.sum_bij (fun (r : Fin M) (hr : r ∈ F) ↦ (φ.symm ⟨r, hr⟩).1)
          (fun r hr ↦ (φ.symm ⟨r, hr⟩).2)
          (fun r₁ hr₁ r₂ hr₂ heq ↦ congrArg Subtype.val (φ.symm.injective (Subtype.ext heq)))
          (fun x hx ↦ ⟨(φ ⟨x, hx⟩).1, (φ ⟨x, hx⟩).2,
            congrArg Subtype.val (Equiv.symm_apply_apply φ ⟨x, hx⟩)⟩)
          (fun r hr ↦ ?_)
        have hrem_x : rem (φ.symm ⟨r, hr⟩).1 = r :=
          congrArg Subtype.val (Equiv.apply_symm_apply φ ⟨r, hr⟩)
        have hx_mod : (φ.symm ⟨r, hr⟩).1 % (M : ℤ) = (r : ℤ) := by rw [← hrem_eq, hrem_x]
        have hx_div := Int.mul_ediv_add_emod (φ.symm ⟨r, hr⟩).1 (M : ℤ)
        have hx_eq : ((φ.symm ⟨r, hr⟩).1 : ℝ) =
            (r : ℝ) + (((φ.symm ⟨r, hr⟩).1 / (M : ℤ) : ℤ) : ℝ) * (M : ℝ) := by
          have : (φ.symm ⟨r, hr⟩).1 = (r : ℤ) + ((φ.symm ⟨r, hr⟩).1 / (M : ℤ)) * (M : ℤ) := by
            linarith
          exact_mod_cast this
        have harg : ((m : ℤ) : ℝ) * ((φ.symm ⟨r, hr⟩).1 : ℝ) / (M : ℝ) =
            ((m : ℤ) : ℝ) * ((r : ℤ) : ℝ) / (M : ℝ) +
              (((m : ℤ) * ((φ.symm ⟨r, hr⟩).1 / (M : ℤ))) : ℤ) := by
          rw [hx_eq]; field_simp [show (M : ℝ) ≠ 0 by positivity]; push_cast; ring
        have hxE : (φ.symm ⟨r, hr⟩).1 ∈ E := hE.mem_toFinset.mp (φ.symm ⟨r, hr⟩).2
        simp only [c_fin, hr, ↓reduceDIte, modulateOp_apply, indicatorSubspace_apply, hxE,
          ↓reduceIte, mul_one, RCLike.inner_apply', star_mul', star_star]
        rw [harg, unitExp_add_int]
        simp [mul_comm]
      · intro j hj
        have hjE : j ∉ E := fun h ↦ hj (hE.mem_toFinset.mpr h)
        simp [f.2 j hjE]
    have hnorm_sq : ‖f‖ ^ 2 = ∑ r : Fin M, ‖star (c_fin r)‖ ^ 2 := by
      change ‖f.1‖ ^ 2 = _
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) f.1
      rw [h2] at hn
      have hts : (∑' j : ℤ, ‖f.1 j‖ ^ 2) = ‖f.1‖ ^ 2 := by
        simpa [Real.rpow_two] using hn.symm
      rw [← hts, tsum_eq_sum (s := hE.toFinset)]
      · symm
        refine (Finset.sum_subset (Finset.subset_univ F)
          fun r _ hrF ↦ by simp [c_fin, hrF]).symm.trans ?_
        refine Finset.sum_bij (fun (r : Fin M) (hr : r ∈ F) ↦ (φ.symm ⟨r, hr⟩).1)
          (fun r hr ↦ (φ.symm ⟨r, hr⟩).2)
          (fun r₁ hr₁ r₂ hr₂ heq ↦ congrArg Subtype.val (φ.symm.injective (Subtype.ext heq)))
          (fun x hx ↦ ⟨(φ ⟨x, hx⟩).1, (φ ⟨x, hx⟩).2,
            congrArg Subtype.val (Equiv.symm_apply_apply φ ⟨x, hx⟩)⟩)
          (fun r hr ↦ by simp [c_fin, hr])
      · intro j hj
        have hjE : j ∉ E := fun h ↦ hj (hE.mem_toFinset.mpr h)
        simp [f.2 j hjE]
    have hframe_eq : (∑' m : Fin M, ‖⟪fam m, f⟫_ℂ‖ ^ 2) = (M : ℝ) * ‖f‖ ^ 2 := by
      rw [tsum_fintype]
      simp_rw [hsum_inner, norm_star]
      rw [sum_fin_unitExp_inner_sq_eq hM (fun r ↦ star (c_fin r)), hnorm_sq]
    exact ⟨(hasSum_fintype _).summable, le_of_eq hframe_eq.symm, le_of_eq hframe_eq⟩
  exact ⟨⟨h12, fun hc ↦ h31 (h34.mpr (h24 hc))⟩,
    ⟨fun hc ↦ h34.mpr (h24 hc), fun h ↦ h12 (h31 h)⟩, h34⟩

/-! ### Lemmas 14, 15, and 16: Multi-set modulation families -/

/-- **Lemma 14** (`khachiaa.tex` Lemma 14 / `\label{lem4.2}`):
Let `E_0, …, E_{L-1} ⊂ ℤ` be finite and pairwise disjoint, and let `E = ⋃_{l ∈ Fin L} E_l`.
Then `{e^{2πim·/M} χ_{E_l}}_{m ∈ Fin M, l ∈ Fin L}` is complete in `ℓ²(E)` if and only if
`{e^{2πim·/M} χ_{E_l}}_{m ∈ Fin M}` is complete in `ℓ²(E_l)` for every `l ∈ Fin L`. -/
theorem isCompleteFamily_modulate_iUnion_iff {L M : ℕ} {E : Fin L → Set ℤ}
    (hE : ∀ l : Fin L, (E l).Finite) (hdisj : Pairwise (Disjoint on E)) :
    InnerProductSpace.IsCompleteFamily ℂ
        (fun lm : Fin L × Fin M ↦
          modulateSubspace M (⋃ l : Fin L, E l) (lm.2 : ℤ)
            ⟨(indicatorSubspace (hE lm.1)).1, fun j hj ↦ by
              classical
              rw [indicatorSubspace_apply,
                ite_eq_right_iff.mpr fun hjE ↦ False.elim (hj (Set.mem_iUnion.mpr ⟨lm.1, hjE⟩))]⟩) ↔
      ∀ l : Fin L,
        InnerProductSpace.IsCompleteFamily ℂ
          (fun m : Fin M ↦ modulateSubspace M (E l) (m : ℤ) (indicatorSubspace (hE l))) := by
  classical
  let U : Set ℤ := ⋃ l : Fin L, E l
  let inc : ∀ l : Fin L, l2Subspace (E l) → l2Subspace U := fun l f ↦
    ⟨f.1, fun j hjU ↦ f.2 j fun hjE ↦ hjU (Set.mem_iUnion.mpr ⟨l, hjE⟩)⟩
  let rest : ∀ l : Fin L, l2Subspace U → l2Subspace (E l) := fun l h ↦
    ⟨⟨fun j : ℤ ↦ if j ∈ E l then h.1 j else 0, by
        have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        refine memℓp_gen ?_
        rw [h2]
        have hs := (lp.memℓp h.1).summable (by rw [h2]; positivity)
        rw [h2] at hs
        refine hs.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
        by_cases hjE : j ∈ E l
        · simp [hjE]
        · simp [hjE]⟩,
      fun j hjE ↦ ite_eq_right_iff.mpr fun hmem ↦ False.elim (hjE hmem)⟩
  refine ⟨fun hcomp l₀ ↦ ?_, fun hall ↦ ?_⟩
  · rw [InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero] at hcomp ⊢
    intro f horth
    have horth_U : ∀ lm : Fin L × Fin M,
        ⟪modulateSubspace M U (lm.2 : ℤ) (inc lm.1 (indicatorSubspace (hE lm.1))),
          inc l₀ f⟫_ℂ = 0 := by
      rintro ⟨l, m⟩
      by_cases hll : l = l₀
      · subst hll
        exact horth m
      · change ⟪modulateOp M (m : ℤ) (indicatorSubspace (hE l)).1, f.1⟫_ℂ = 0
        rw [lp.inner_eq_tsum]
        refine (tsum_congr fun j ↦ ?_).trans tsum_zero
        rw [RCLike.inner_apply']
        by_cases hj : j ∈ E l
        · have hj0 : j ∉ E l₀ := fun hj₀ ↦ Set.disjoint_left.mp (hdisj hll) hj hj₀
          simp [f.2 j hj0]
        · simp [modulateOp_apply, hj]
    have h0 := hcomp (inc l₀ f) horth_U
    exact Subtype.ext (congrArg (fun u : l2Subspace U ↦ u.1) h0)
  · rw [InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero]
    intro h horth
    ext j
    simp only [ZeroMemClass.coe_zero]
    by_cases hjU : j ∈ U
    · obtain ⟨l₀, hjl₀⟩ := Set.mem_iUnion.mp hjU
      have horth_l₀ : ∀ m : Fin M,
          ⟪modulateSubspace M (E l₀) (m : ℤ) (indicatorSubspace (hE l₀)), rest l₀ h⟫_ℂ = 0 := by
        intro m
        have h1 := horth (l₀, m)
        rw [← h1]
        change ⟪modulateOp M (m : ℤ) (indicatorSubspace (hE l₀)).1, (rest l₀ h).1⟫_ℂ =
          ⟪modulateOp M (m : ℤ) (indicatorSubspace (hE l₀)).1, h.1⟫_ℂ
        rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
        refine tsum_congr fun z ↦ ?_
        by_cases hz : z ∈ E l₀
        · simp [rest, hz]
        · simp [modulateOp_apply, hz]
      have hrest0 := (InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero.mp (hall l₀))
        (rest l₀ h) horth_l₀
      have hval := congrArg (fun u : l2Subspace (E l₀) ↦ u.1 j) hrest0
      simpa [rest, hjl₀] using hval
    · exact h.2 j hjU

/-- **Lemma 15** (`khachiaa.tex` Lemma 15 / `\label{lem4.3}`):
Let `E_0, …, E_{L-1} ⊂ ℤ` be finite and pairwise disjoint, and let `E = ⋃_{l ∈ Fin L} E_l`.
Then `{e^{2πim·/M} χ_{E_l}}_{m ∈ Fin M, l ∈ Fin L}` is a tight frame for `ℓ²(E)` with frame bound
`M` if and only if `{e^{2πim·/M} χ_{E_l}}_{m ∈ Fin M}` is a tight frame for `ℓ²(E_l)` with frame
bound `M` for every `l ∈ Fin L`. -/
theorem isTightFrame_modulate_iUnion_iff {L M : ℕ} (hM : 0 < M) {E : Fin L → Set ℤ}
    (hE : ∀ l : Fin L, (E l).Finite) (hdisj : Pairwise (Disjoint on E)) :
    InnerProductSpace.IsTightFrame ℂ
        (fun lm : Fin L × Fin M ↦
          modulateSubspace M (⋃ l : Fin L, E l) (lm.2 : ℤ)
            ⟨(indicatorSubspace (hE lm.1)).1, fun j hj ↦ by
              classical
              rw [indicatorSubspace_apply,
                ite_eq_right_iff.mpr fun hjE ↦ False.elim (hj (Set.mem_iUnion.mpr ⟨lm.1, hjE⟩))]⟩)
        (M : ℝ) ↔
      ∀ l : Fin L,
        InnerProductSpace.IsTightFrame ℂ
          (fun m : Fin M ↦
            modulateSubspace M (E l) (m : ℤ) (indicatorSubspace (hE l))) (M : ℝ) := by
  classical
  let U : Set ℤ := ⋃ l : Fin L, E l
  let inc : ∀ l : Fin L, l2Subspace (E l) → l2Subspace U := fun l f ↦
    ⟨f.1, fun j hjU ↦ f.2 j fun hjE ↦ hjU (Set.mem_iUnion.mpr ⟨l, hjE⟩)⟩
  let rest : ∀ l : Fin L, l2Subspace U → l2Subspace (E l) := fun l h ↦
    ⟨⟨fun j : ℤ ↦ if j ∈ E l then h.1 j else 0, by
        have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        refine memℓp_gen ?_
        rw [h2]
        have hs := (lp.memℓp h.1).summable (by rw [h2]; positivity)
        rw [h2] at hs
        refine hs.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
        by_cases hjE : j ∈ E l
        · simp [hjE]
        · simp [hjE]⟩,
      fun j hjE ↦ ite_eq_right_iff.mpr fun hmem ↦ False.elim (hjE hmem)⟩
  refine ⟨fun htf l₀ ↦ ?_, fun hall ↦ ?_⟩
  · rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff] at htf ⊢
    refine ⟨htf.1, le_rfl, fun f ↦ ?_⟩
    have heq_norm : ‖inc l₀ f‖ = ‖f‖ := rfl
    have hsum_eq : (∑' lm : Fin L × Fin M,
        ‖⟪modulateSubspace M U (lm.2 : ℤ) (inc lm.1 (indicatorSubspace (hE lm.1))),
          inc l₀ f⟫_ℂ‖ ^ 2) =
        ∑' m : Fin M,
          ‖⟪modulateSubspace M (E l₀) (m : ℤ) (indicatorSubspace (hE l₀)), f⟫_ℂ‖ ^ 2 := by
      rw [tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_eq_single l₀ (fun l _ hll ↦ ?_)
        (fun h ↦ False.elim (h (Finset.mem_univ l₀)))
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have h0 : ⟪modulateSubspace M U (m : ℤ) (inc l (indicatorSubspace (hE l))),
          inc l₀ f⟫_ℂ = 0 := by
        change ⟪modulateOp M (m : ℤ) (indicatorSubspace (hE l)).1, f.1⟫_ℂ = 0
        rw [lp.inner_eq_tsum]
        refine (tsum_congr fun j ↦ ?_).trans tsum_zero
        rw [RCLike.inner_apply']
        by_cases hj : j ∈ E l
        · have hj0 : j ∉ E l₀ := fun hj₀ ↦ Set.disjoint_left.mp (hdisj hll) hj hj₀
          simp [f.2 j hj0]
        · simp [modulateOp_apply, hj]
      simp [h0]
    have hframe := (htf.2.2 (inc l₀ f)).2
    rw [hsum_eq, heq_norm] at hframe
    exact ⟨(hasSum_fintype _).summable, hframe.1, hframe.2⟩
  · rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff]
    refine ⟨by positivity, le_rfl, fun h ↦ ?_⟩
    have hnorm_split : ‖h‖ ^ 2 = ∑ l : Fin L, ‖rest l h‖ ^ 2 := by
      change ‖h.1‖ ^ 2 = ∑ l : Fin L, ‖(rest l h).1‖ ^ 2
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hn : ‖h.1‖ ^ 2 = ∑' j : ℤ, ‖h.1 j‖ ^ 2 := by
        have h' := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) h.1
        rw [h2] at h'
        simpa [Real.rpow_two] using h'
      have hnl : ∀ l : Fin L, ‖(rest l h).1‖ ^ 2 = ∑' j : ℤ, ‖(rest l h).1 j‖ ^ 2 := by
        intro l
        have h' := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (rest l h).1
        rw [h2] at h'
        simpa [Real.rpow_two] using h'
      rw [hn]
      simp_rw [hnl]
      rw [← Summable.tsum_finsetSum]
      · refine tsum_congr fun j ↦ ?_
        by_cases hjU : j ∈ U
        · obtain ⟨l₀, hjl₀⟩ := Set.mem_iUnion.mp hjU
          rw [Finset.sum_eq_single l₀]
          · simp [rest, hjl₀]
          · intro l _ hll
            have hjl : j ∉ E l := fun hjl ↦ Set.disjoint_left.mp (hdisj hll) hjl hjl₀
            simp [rest, hjl]
          · intro h'; exact False.elim (h' (Finset.mem_univ l₀))
        · have h0 : ∀ l : Fin L, j ∉ E l := fun l hjl ↦ hjU (Set.mem_iUnion.mpr ⟨l, hjl⟩)
          simp [rest, h0, h.2 j hjU]
      · intro l _
        have hs := (lp.memℓp (rest l h).1).summable (by rw [h2]; positivity)
        rw [h2] at hs
        simpa [Real.rpow_two] using hs
    have hinner_eq : ∀ (l : Fin L) (m : Fin M),
        ⟪modulateSubspace M U (m : ℤ) (inc l (indicatorSubspace (hE l))), h⟫_ℂ =
          ⟪modulateSubspace M (E l) (m : ℤ) (indicatorSubspace (hE l)), rest l h⟫_ℂ := by
      intro l m
      change ⟪modulateOp M (m : ℤ) (indicatorSubspace (hE l)).1, h.1⟫_ℂ =
        ⟪modulateOp M (m : ℤ) (indicatorSubspace (hE l)).1, (rest l h).1⟫_ℂ
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun j ↦ ?_
      by_cases hj : j ∈ E l
      · simp [rest, hj]
      · simp [modulateOp_apply, hj]
    have hframe_eq : (∑' lm : Fin L × Fin M,
        ‖⟪modulateSubspace M U (lm.2 : ℤ) (inc lm.1 (indicatorSubspace (hE lm.1))), h⟫_ℂ‖ ^ 2) =
        (M : ℝ) * ‖h‖ ^ 2 := by
      rw [tsum_fintype, Fintype.sum_prod_type, hnorm_split, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hl := ((InnerProductSpace.isHilbertFrame_iff.mp
        (InnerProductSpace.isTightFrame_iff.mp (hall l))).2.2 (rest l h))
      have hleq : (∑' m : Fin M,
          ‖⟪modulateSubspace M (E l) (m : ℤ) (indicatorSubspace (hE l)), rest l h⟫_ℂ‖ ^ 2) =
          (M : ℝ) * ‖rest l h‖ ^ 2 :=
        le_antisymm hl.2.2 hl.2.1
      rw [tsum_fintype] at hleq
      simp_rw [hinner_eq]
      exact hleq
    exact ⟨(hasSum_fintype _).summable, le_of_eq hframe_eq.symm, le_of_eq hframe_eq⟩

/-- **Lemma 16** (`khachiaa.tex` Lemma 16 / `\label{lem4.4}`):
Let `E_0, …, E_{L-1} ⊂ ℤ` be finite and pairwise disjoint, and let `E = ⋃_{l ∈ Fin L} E_l`.
Then the following four statements are equivalent:
1. `{e^{2πim·/M} χ_{E_l}}_{m ∈ Fin M, l ∈ Fin L}` is a tight frame for `ℓ²(E)` with frame bound `M`.
2. `{e^{2πim·/M} χ_{E_l}}_{m ∈ Fin M, l ∈ Fin L}` is complete in `ℓ²(E)`.
3. For every `l ∈ Fin L`, `E_l` is `Mℤ`-congruent to a subset of `{0, …, M - 1}`.
4. For every `l ∈ Fin L` and `j : ℤ`, `∑' k : ℤ, χ_{E_l}(j + kM) ≤ 1`. -/
theorem characterization_modulate_iUnion {L M : ℕ} (hM : 0 < M) {E : Fin L → Set ℤ}
    (hE : ∀ l : Fin L, (E l).Finite) (hdisj : Pairwise (Disjoint on E))
    [∀ l : Fin L, DecidablePred (· ∈ E l)] :
    let fam : Fin L × Fin M → l2Subspace (⋃ l : Fin L, E l) :=
      fun lm ↦ modulateSubspace M (⋃ l : Fin L, E l) (lm.2 : ℤ)
        ⟨(indicatorSubspace (hE lm.1)).1, fun j hj ↦ by
          rw [indicatorSubspace_apply,
            ite_eq_right_iff.mpr fun hjE ↦ False.elim (hj (Set.mem_iUnion.mpr ⟨lm.1, hjE⟩))]⟩
    (InnerProductSpace.IsTightFrame ℂ fam (M : ℝ) ↔
      InnerProductSpace.IsCompleteFamily ℂ fam) ∧
    (InnerProductSpace.IsCompleteFamily ℂ fam ↔
      ∀ l : Fin L, ∃ B ⊆ Set.Ico (0 : ℤ) M, IsCongruentMod M (E l) B) ∧
    ((∀ l : Fin L, ∃ B ⊆ Set.Ico (0 : ℤ) M, IsCongruentMod M (E l) B) ↔
      ∀ (l : Fin L) (j : ℤ), (∑' k : ℤ, if j + k * (M : ℤ) ∈ E l then (1 : ℕ) else 0) ≤ 1) := by
  intro fam
  have h12 : InnerProductSpace.IsTightFrame ℂ fam (M : ℝ) ↔
      InnerProductSpace.IsCompleteFamily ℂ fam := by
    rw [isTightFrame_modulate_iUnion_iff hM hE hdisj,
      isCompleteFamily_modulate_iUnion_iff hE hdisj]
    exact forall_congr' fun l ↦ (characterization_modulate_indicator hM (hE l)).1
  have h23 : InnerProductSpace.IsCompleteFamily ℂ fam ↔
      ∀ l : Fin L, ∃ B ⊆ Set.Ico (0 : ℤ) M, IsCongruentMod M (E l) B := by
    rw [isCompleteFamily_modulate_iUnion_iff hE hdisj]
    exact forall_congr' fun l ↦ (characterization_modulate_indicator hM (hE l)).2.1
  have h34 : (∀ l : Fin L, ∃ B ⊆ Set.Ico (0 : ℤ) M, IsCongruentMod M (E l) B) ↔
      ∀ (l : Fin L) (j : ℤ),
        (∑' k : ℤ, if j + k * (M : ℤ) ∈ E l then (1 : ℕ) else 0) ≤ 1 := by
    refine ⟨fun h l ↦ ((characterization_modulate_indicator hM (hE l)).2.2.mp (h l)),
      fun h l ↦ ((characterization_modulate_indicator hM (hE l)).2.2.mpr (h l))⟩
  exact ⟨h12, h23, h34⟩

end Papers.arxiv_2409_03423
