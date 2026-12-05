module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Tuvi Etzion, Ron M.
   Roth, "On Nearly Perfect Covering Codes", arXiv:2405.00258, https://arxiv.org/abs/2405.00258,
   DOI: https://doi.org/10.1109/tit.2025.3528303. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00258.Constructions
public import PaperLib.InformationTheory.Coding.NonlinearMacWilliams
import PaperLib.InformationTheory.Coding.BinaryMacWilliams

/-!
# Weight Distribution of NP1CCs: Background, External Distance, and Transform System

Formalizes Section IV.A, Example 2,
and Section IV.B through `\label{eq:solution}` and Table 1 of Boruchovsky,
Etzion, and Roth, *On Nearly Perfect Covering Codes* (`main.tex`).
-/

public section

namespace Papers.arxiv_2405_00258

open InformationTheory TauCeti Finset Function Set Polynomial

section Helpers
private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma zmod2_pi_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self (x i)
private lemma zmod2_pi_add_cancel_left {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y :=
  funext fun i ↦ by rw [Pi.add_apply, Pi.add_apply, ← add_assoc, zmod2_add_self, zero_add]
private lemma hammingDist_zmod2_eq_hammingNorm_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist x y = hammingNorm (x + y) := by rw [hammingDist_eq_hammingNorm]; congr 1; ext; simp
private lemma hammingNorm_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    hammingNorm (Pi.single i (1 : ZMod 2) : ι → ZMod 2) = 1 := by
  simpa using (hammingDist_eq_one_iff_exists_single (0 : ι → ZMod 2)
    (Pi.single i (1 : ZMod 2))).mpr ⟨i, by simp⟩
private lemma card_option_nonzeroBitVec (r : ℕ) :
    Fintype.card (Option (NonzeroBitVec r)) = 2 ^ r := by
  have := Nat.one_le_pow r 2 (by decide); rw [Fintype.card_option, card_nonzeroBitVec]; omega

private lemma pow_two_eq_two_mul_pred {r : ℕ} (hr : 1 ≤ r) : 2 ^ r = 2 * 2 ^ (r - 1) := by
  conv_lhs => rw [← Nat.succ_pred_eq_of_pos hr, pow_succ', Nat.pred_eq_sub_one]

private lemma card_filter_dotProduct_eq {r : ℕ} {a : Fin r → ZMod 2} (ha : a ≠ 0) (b : ZMod 2) :
    (Finset.univ.filter fun x : Fin r → ZMod 2 ↦ dotProduct a x = b).card = 2 ^ (r - 1) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin r, a i ≠ 0 := by by_contra h; push Not at h; exact ha (funext h)
  have hi₀1 : a i₀ = 1 := (zmod2_eq_zero_or_one (a i₀)).resolve_left hi₀
  let T : Finset (Fin r → ZMod 2) := Finset.univ.filter fun x ↦ x i₀ = 0
  let φ : (Fin r → ZMod 2) → (Fin r → ZMod 2) := fun x ↦
    x + (dotProduct a x + b) • Pi.single i₀ 1
  have hdot_s : dotProduct a (Pi.single i₀ (1 : ZMod 2)) = 1 := by
    rw [dotProduct, Fintype.sum_eq_single i₀ (fun j hj ↦ by simp [hj])]; simp [hi₀1]
  have hbij : (Finset.univ.filter fun x : Fin r → ZMod 2 ↦ dotProduct a x = b) = T.image φ := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, T]
    refine ⟨fun hy ↦ ⟨y + y i₀ • Pi.single i₀ 1, by simp [zmod2_add_self], ?_⟩,
      fun ⟨x, _, hxy⟩ ↦ ?_⟩
    · ext j; simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct_add,
        dotProduct_smul, hdot_s, mul_one, hy]
      by_cases hj : j = i₀
      · subst hj; simp only [Pi.single_eq_same, mul_one]
        generalize y j = y0; generalize b = b0; revert y0 b0; decide
      · simp [Pi.single_eq_of_ne hj]
    · simp only [← hxy, φ, dotProduct_add, dotProduct_smul, hdot_s, smul_eq_mul, mul_one,
        ← add_assoc, zmod2_add_self, zero_add]
  have hinj : Set.InjOn φ T := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    ext j; by_cases hj : j = i₀
    · subst hj; exact (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
    · simpa [φ, Pi.single_eq_of_ne hj] using congrFun heq j
  have hT_card : 2 * T.card = 2 ^ r := by
    let ψ : (Fin r → ZMod 2) → (Fin r → ZMod 2) := fun x ↦ x + Pi.single i₀ 1
    have hdisj : Disjoint T (T.image ψ) := Finset.disjoint_left.mpr fun y hyT hyimg ↦ by
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hyimg
      have hy0 := (Finset.mem_filter.mp hyT).2; simp [ψ, (Finset.mem_filter.mp hxT).2] at hy0
    have hunion : T ∪ T.image ψ = Finset.univ := by
      ext y; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases zmod2_eq_zero_or_one (y i₀) with hy0 | hy1
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨y + Pi.single i₀ 1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hy1, zmod2_add_self]⟩,
          funext fun _ ↦ by simp [ψ, add_assoc, zmod2_add_self]⟩)
    have hcard_u := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h),
      Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ZMod.card, ← two_mul] at hcard_u; exact hcard_u.symm
  have hpow := pow_two_eq_two_mul_pred (by rcases i₀ with ⟨_, _⟩; omega : 1 ≤ r)
  rw [hbij, Finset.card_image_of_injOn hinj]; omega

private lemma hammingNorm_option_dotProduct {r : ℕ} {a : Fin r → ZMod 2} (ha : a ≠ 0) (c : ZMod 2) :
    hammingNorm (fun o : Option (NonzeroBitVec r) ↦ o.elim c (fun v ↦ dotProduct a v.1)) =
      (if c = 0 then 0 else 1) + 2 ^ (r - 1) := by
  have hbij : (Finset.univ.filter fun v : NonzeroBitVec r ↦ dotProduct a v.1 ≠ 0).card =
      (Finset.univ.filter fun x : Fin r → ZMod 2 ↦ dotProduct a x = 1).card := by
    refine Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (zmod2_eq_zero_or_one _).resolve_left (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h ↦ NonzeroBitVec.ext h) fun x hx ↦ ?_
    have hx1 : dotProduct a x = 1 := (Finset.mem_filter.mp hx).2
    exact ⟨⟨x, fun h0 ↦ by simp [h0] at hx1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx1]; decide⟩, rfl⟩
  rw [hammingNorm, Finset.card_filter, Fintype.sum_option]
  change (if c ≠ 0 then 1 else 0) +
    (∑ v : NonzeroBitVec r, if dotProduct a v.1 ≠ 0 then 1 else 0) = _
  rw [← Finset.card_filter, hbij, card_filter_dotProduct_eq ha 1]; by_cases hc : c = 0 <;> simp [hc]

private lemma dual_finset_eq_image {r : ℕ} {D : Set (Option (NonzeroBitVec r) → ZMod 2)}
    {f : (Fin r → ZMod 2) → (Option (NonzeroBitVec r) → ZMod 2)} (hf_inj : Function.Injective f)
    (hmem : ∀ u, u ∈ D ↔ ∃ a, u = f a) (w : ℕ) :
    D.weightDistribution w = (Finset.univ.filter fun a ↦ hammingNorm (f a) = w).card := by
  have hD_fin : (Set.toFinite D).toFinset = Finset.univ.image f := by
    ext u; rw [Set.Finite.mem_toFinset, Finset.mem_image, hmem]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Finset.mem_univ a, ha.symm⟩, fun ⟨a, _, ha⟩ ↦ ⟨a, ha.symm⟩⟩
  rw [Set.weightDistribution_eq_card_filter (Set.toFinite D), hD_fin, Finset.filter_image,
    Finset.card_image_of_injective _ hf_inj]

private lemma option_dot_injective {r : ℕ} (g : (Fin r → ZMod 2) → ZMod 2) :
    Function.Injective (fun a : Fin r → ZMod 2 ↦
      fun o : Option (NonzeroBitVec r) ↦ o.elim (g a) (fun v ↦ dotProduct a v.1)) := by
  intro a₁ a₂ h; by_contra hne
  have hdiff : a₁ + a₂ ≠ 0 := fun h0 ↦ hne (by
    simpa [add_assoc, zmod2_pi_add_self] using congrArg (· + a₂) h0)
  obtain ⟨i₀, hi₀⟩ : ∃ i, (a₁ + a₂) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hdiff (funext hall)
  let x : Fin r → ZMod 2 := Pi.single i₀ 1
  have heq : dotProduct a₁ x = dotProduct a₂ x :=
    congrFun h (some ⟨x, fun h0 ↦ by simpa [x] using congrFun h0 i₀⟩)
  have hdot : dotProduct (a₁ + a₂) x = 0 := by rw [add_dotProduct, heq, zmod2_add_self]
  rw [dotProduct, Fintype.sum_eq_single i₀ (fun j hj ↦ by simp [x, hj])] at hdot
  exact hi₀ (by simpa [x] using hdot)
end Helpers

section MacWilliamsBackground
variable {ι : Type*} [Fintype ι]
/-- Distance distribution as the average of coset weight distributions. -/
theorem distDistrib_eq_avg_translateCode (C : Set (ι → ZMod 2)) (i : ℕ) :
    distDistrib C i =
      (∑ c ∈ (Set.toFinite C).toFinset, ((translateCode c C).weightDistribution i : ℚ)) /
        (Nat.card C : ℚ) := by
  simp_rw [translateCode_def]; exact distDistrib_eq_avg_translate C i
/-- `IsDistanceInvariant` restated with `translateCode`. -/
theorem isDistanceInvariant_translateCode_iff {C : Set (ι → ZMod 2)} :
    IsDistanceInvariant C ↔
      ∀ e ∈ C, ∀ i, (translateCode e C).weightDistribution i = C.weightDistribution i := by
  simp_rw [translateCode_def]; exact isDistanceInvariant_iff
/-- For any distance-invariant binary code `C`, `distTransform C i = weightTransform C i`. -/
theorem distTransform_eq_weightTransform_of_isDistanceInvariant {C : Set (ι → ZMod 2)}
    (hC : IsDistanceInvariant C) (i : ℕ) : distTransform C i = weightTransform C i := by
  rw [distTransform_eq_sum_krawtchouk, weightTransform_eq_sum_krawtchouk]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [distDistrib_eq_weightDistribution_of_isDistanceInvariant hC j]
/-- Support inclusion `\label{eq:A'support}`: `weightTransform C i ≠ 0 → distTransform C i ≠ 0`. -/
theorem support_weightTransform_subset {C : Set (ι → ZMod 2)} {i : ℕ}
    (h : weightTransform C i ≠ 0) : distTransform C i ≠ 0 :=
  fun h0 ↦ h (weightTransform_eq_zero_of_distTransform_eq_zero h0)
/-- **Delsarte–MacWilliams uniqueness**. -/
theorem thm_uniqueness {C : Set (ι → ZMod 2)} (hC : C.Nonempty) (e₁ e₂ : ι → ZMod 2)
    (heq : ∀ i < externalDist C,
      (translateCode e₁ C).weightDistribution i = (translateCode e₂ C).weightDistribution i)
    (i : ℕ) :
    (translateCode e₁ C).weightDistribution i = (translateCode e₂ C).weightDistribution i := by
  simp_rw [translateCode_def] at heq ⊢
  exact eq_weightDistribution_translate_of_eq_lt_externalDist hC e₁ e₂ heq i
/-- A zeroed code is distance invariant when `externalDist C ≤ C.hammingMinDist`. -/
theorem isDistanceInvariant_of_externalDist_le_hammingMinDist {C : Set (ι → ZMod 2)}
    (h0 : IsZeroedCode C) (hd : externalDist C ≤ C.hammingMinDist) : IsDistanceInvariant C :=
  isDistanceInvariant_of_hammingMinDist_ge_externalDist (isZeroedCode_iff.mp h0) hd
/-- The covering radius of a nonempty binary code is bounded above by its external distance. -/
theorem coveringRadius_le_externalDist_code {C : Set (ι → ZMod 2)} (hC : C.Nonempty) :
    coveringRadius C ≤ externalDist C := coveringRadius_le_externalDist hC
/-- For any binary linear code `C`, `weightTransform C w` equals the dual weight distribution. -/
theorem weightTransform_linearCode (C : LinearCode (ZMod 2) ι) (w : ℕ) :
    weightTransform (C : Set (ι → ZMod 2)) w =
      ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution w : ℚ) := by
  rw [weightTransform_eq_sum_krawtchouk]
  have hmw := congrArg (Int.cast : ℤ → ℚ) (TauCeti.binary_macWilliams_identity C w)
  push_cast at hmw
  have hcard : (Nat.card ↥C : ℚ) = (2 : ℚ) ^ Module.finrank (ZMod 2) C := by
    exact_mod_cast TauCeti.natCard_binaryLinearCode C
  have hpos : (Nat.card ↥C : ℚ) ≠ 0 := by rw [hcard]; positivity
  change (Nat.card ↥C : ℚ)⁻¹ * _ = _; rw [← hmw, ← hcard, inv_mul_cancel_left₀ hpos]
end MacWilliamsBackground

section LinearNP1CCContinued
/-- Univariate Type A weight enumerator polynomial `\AA_1(y)`. -/
noncomputable def typeAWeightPoly (n : ℕ) : Polynomial ℚ :=
  Polynomial.C (n : ℚ)⁻¹ * (1 + Polynomial.X) ^ n +
    Polynomial.C (1 - (n : ℚ)⁻¹) * (1 - Polynomial.X ^ 2) ^ (n / 2)
/-- Definitional expansion of `typeAWeightPoly`. -/
theorem typeAWeightPoly_def (n : ℕ) :
    typeAWeightPoly n = Polynomial.C (n : ℚ)⁻¹ * (1 + Polynomial.X) ^ n +
      Polynomial.C (1 - (n : ℚ)⁻¹) * (1 - Polynomial.X ^ 2) ^ (n / 2) := by
  unfold typeAWeightPoly; rfl
/-- Univariate Type B weight enumerator polynomial `\AA_2(y)`. -/
noncomputable def typeBWeightPoly (n : ℕ) : Polynomial ℚ :=
  Polynomial.C (n : ℚ)⁻¹ * (1 + Polynomial.X) ^ n +
    Polynomial.C (1 / 2 - (n : ℚ)⁻¹) * (1 + Polynomial.X) ^ (n / 2) *
      (1 - Polynomial.X) ^ (n / 2) +
    Polynomial.C (1 / 2 : ℚ) * (1 + Polynomial.X) ^ (n / 2 - 1) *
      (1 - Polynomial.X) ^ (n / 2 + 1)
/-- Definitional expansion of `typeBWeightPoly`. -/
theorem typeBWeightPoly_def (n : ℕ) :
    typeBWeightPoly n = Polynomial.C (n : ℚ)⁻¹ * (1 + Polynomial.X) ^ n +
      Polynomial.C (1 / 2 - (n : ℚ)⁻¹) * (1 + Polynomial.X) ^ (n / 2) *
        (1 - Polynomial.X) ^ (n / 2) +
      Polynomial.C (1 / 2 : ℚ) * (1 + Polynomial.X) ^ (n / 2 - 1) *
        (1 - Polynomial.X) ^ (n / 2 + 1) := by
  unfold typeBWeightPoly; rfl

private lemma dual_checkedBy_eq_generatedBy {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) : Submodule.euclideanDual H.checkedBy = H.generatedBy := by
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]

/-- Membership characterization of `(linearTypeACode r)^⊥`. -/
theorem mem_euclideanDual_linearTypeACode_iff {r : ℕ} {u : Option (NonzeroBitVec r) → ZMod 2} :
    u ∈ Submodule.euclideanDual (linearTypeACode r) ↔
      ∃ a : Fin r → ZMod 2, u = fun o ↦ o.elim 0 (fun v ↦ dotProduct a v.1) := by
  rw [linearTypeACode_def, dual_checkedBy_eq_generatedBy, Matrix.mem_generatedBy_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, funext fun o ↦ ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, funext fun o ↦ ?_⟩⟩ <;>
    [rw [← ha]; rw [ha]] <;> cases o <;> simp [Matrix.vecMul, dotProduct]

/-- Exact MacWilliams weight transform of `linearTypeACode r`. -/
theorem weightTransform_linearTypeACode (r w : ℕ) :
    weightTransform (linearTypeACode r : Set (Option (NonzeroBitVec r) → ZMod 2)) w =
      if w = 0 then 1 else if w = 2 ^ (r - 1) then (2 ^ r - 1 : ℚ) else 0 := by
  classical
  rw [weightTransform_linearCode, dual_finset_eq_image (option_dot_injective fun _ ↦ 0)
    (fun _ ↦ mem_euclideanDual_linearTypeACode_iff)]
  have hwt : ∀ a : Fin r → ZMod 2,
      hammingNorm (fun o : Option (NonzeroBitVec r) ↦ o.elim 0 (fun v ↦ dotProduct a v.1)) =
        if a = 0 then 0 else 2 ^ (r - 1) := fun a ↦ by
    by_cases ha : a = 0
    · subst ha; rw [show (fun o : Option (NonzeroBitVec r) ↦ o.elim (0 : ZMod 2)
        (fun v ↦ dotProduct (0 : Fin r → ZMod 2) v.1)) = 0 from funext fun o ↦ by cases o <;> simp]
      simp
    · simp [ha, hammingNorm_option_dotProduct ha 0]
  simp_rw [hwt]; have hpos : 0 < 2 ^ (r - 1) := by positivity
  by_cases hw0 : w = 0
  · subst hw0; rw [show (Finset.univ.filter fun a : Fin r → ZMod 2 ↦
      (if a = 0 then 0 else 2 ^ (r - 1)) = 0) = {0} from by
        ext a; by_cases ha : a = 0 <;> simp [ha]]; simp
  · simp only [hw0, ↓reduceIte]; by_cases hwh : w = 2 ^ (r - 1)
    · subst hwh; rw [show (Finset.univ.filter fun a : Fin r → ZMod 2 ↦
        (if a = 0 then 0 else 2 ^ (r - 1)) = 2 ^ (r - 1)) = Finset.univ.erase 0 from by
          ext a; by_cases ha : a = 0 <;> simp [ha, hpos.ne],
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
        Nat.cast_sub (Nat.one_le_pow r 2 (by decide))]; simp
    · simp only [hwh, ↓reduceIte]; rw [show (Finset.univ.filter fun a : Fin r → ZMod 2 ↦
        (if a = 0 then 0 else 2 ^ (r - 1)) = w) = ∅ from by
          ext a; by_cases ha : a = 0 <;> simp [ha, Ne.symm hw0, Ne.symm hwh]]; simp

/-- Homogeneous bivariate transform polynomial `\AA'_{C_1}(x, y)` of `linearTypeACode r`. -/
theorem weightTransformPoly_linearTypeACode {r : ℕ} (hr : 1 ≤ r) :
    weightTransformPoly (linearTypeACode r : Set (Option (NonzeroBitVec r) → ZMod 2)) =
      MvPolynomial.X 0 ^ (2 ^ r) + MvPolynomial.C ((2 ^ r : ℚ) - 1) *
        MvPolynomial.X 0 ^ (2 ^ (r - 1)) * MvPolynomial.X 1 ^ (2 ^ (r - 1)) := by
  rw [weightTransformPoly_def, card_option_nonzeroBitVec]
  have h2pow := pow_two_eq_two_mul_pred hr; have hpos : 0 < 2 ^ (r - 1) := by positivity
  let s : Finset ℕ := {0, 2 ^ (r - 1)}
  rw [← Finset.sum_subset (s₁ := s) (fun w hw ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Finset.mem_range]; rcases hw with rfl | rfl <;> omega)]
  · rw [Finset.sum_pair hpos.ne]
    simp [weightTransform_linearTypeACode r, show 2 ^ r - 2 ^ (r - 1) = 2 ^ (r - 1) by omega]
  · intro w _ hws; simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hws
    simp [weightTransform_linearTypeACode r, hws.1, hws.2]

private lemma linearNP1CC_card_div {r : ℕ} {C : Set (Option (NonzeroBitVec r) → ZMod 2)}
    (hc : Nat.card C = 2 ^ (2 ^ r - r)) :
    (Nat.card C : ℚ) / (2 : ℚ) ^ (2 ^ r) = ((2 ^ r : ℕ) : ℚ)⁻¹ := by
  have hlt : r < 2 ^ r := Nat.lt_two_pow_self; rw [hc]; push_cast
  rw [show (2 : ℚ) ^ (2 ^ r) = (2 : ℚ) ^ (2 ^ r - r) * (2 : ℚ) ^ r by
    rw [← pow_add, Nat.sub_add_cancel hlt.le]]
  have hnz : ((2 : ℚ) ^ (2 ^ r - r)) ≠ 0 := by positivity
  field_simp [hnz]

/-- **Example 2, Part 1**. -/
theorem ex_linearNP1CCcontinued_typeA {r : ℕ} (hr : 1 ≤ r) :
    Polynomial.map (Int.castRingHom ℚ)
        (linearTypeACode r : Set (Option (NonzeroBitVec r) → ZMod 2)).weightPolynomial =
      typeAWeightPoly (2 ^ r) := by
  have hcard := linearNP1CC_card_div (natCard_linearTypeACode r)
  have h2 := pow_two_eq_two_mul_pred hr
  rw [weightPolynomial_eq_weightTransformPolynomial, weightTransformPoly_linearTypeACode hr,
    card_option_nonzeroBitVec, typeAWeightPoly_def, hcard, show 2 ^ r / 2 = 2 ^ (r - 1) by omega,
    Algebra.smul_def, Polynomial.algebraMap_eq]
  simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq, map_sub, map_one,
    Nat.cast_pow, Nat.cast_ofNat]
  have hprod : ((1 + Polynomial.X : Polynomial ℚ) ^ 2 ^ (r - 1)) *
      (1 - Polynomial.X) ^ 2 ^ (r - 1) = (1 - Polynomial.X ^ 2) ^ 2 ^ (r - 1) := by
    rw [← mul_pow]; congr 1; ring
  have hne : ((2 : ℚ) ^ r) ≠ 0 := by positivity
  have hc_eq : Polynomial.C ((2 : ℚ) ^ r)⁻¹ * (Polynomial.C 2 ^ r - 1) =
      1 - Polynomial.C ((2 : ℚ) ^ r)⁻¹ := by
    rw [← map_pow, ← map_one Polynomial.C, ← map_sub, ← Polynomial.C_mul, ← map_sub]
    congr 1; field_simp [hne]
  rw [mul_assoc (Polynomial.C 2 ^ r - 1), hprod, mul_add, ← mul_assoc, hc_eq]

/-- Membership characterization of `(linearTypeBCode r v₀)^⊥`. -/
theorem mem_euclideanDual_linearTypeBCode_iff {r : ℕ} (v₀ : NonzeroBitVec r)
    {u : Option (NonzeroBitVec r) → ZMod 2} :
    u ∈ Submodule.euclideanDual (linearTypeBCode r v₀) ↔
      ∃ a : Fin r → ZMod 2, u = fun o ↦ o.elim (dotProduct a v₀.1) (fun v ↦ dotProduct a v.1) := by
  rw [linearTypeBCode_def, dual_checkedBy_eq_generatedBy, Matrix.mem_generatedBy_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, funext fun o ↦ ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, funext fun o ↦ ?_⟩⟩ <;>
    [rw [← ha]; rw [ha]] <;> cases o <;> simp [Matrix.vecMul, dotProduct]

/-- Exact MacWilliams weight transform of `linearTypeBCode r v₀`. -/
theorem weightTransform_linearTypeBCode (r : ℕ) (v₀ : NonzeroBitVec r) (w : ℕ) :
    weightTransform (linearTypeBCode r v₀ : Set (Option (NonzeroBitVec r) → ZMod 2)) w =
      if w = 0 then 1 else if w = 2 ^ (r - 1) then (2 ^ (r - 1) - 1 : ℚ)
      else if w = 2 ^ (r - 1) + 1 then (2 ^ (r - 1) : ℚ) else 0 := by
  classical
  rw [weightTransform_linearCode, dual_finset_eq_image
    (option_dot_injective fun a : Fin r → ZMod 2 ↦ dotProduct a v₀.1)
    (fun _ ↦ mem_euclideanDual_linearTypeBCode_iff v₀)]
  have hwt : ∀ a : Fin r → ZMod 2,
      hammingNorm (fun o : Option (NonzeroBitVec r) ↦
        o.elim (dotProduct a v₀.1) (fun v ↦ dotProduct a v.1)) =
        if a = 0 then 0 else if dotProduct a v₀.1 = 0 then 2 ^ (r - 1) else 2 ^ (r - 1) + 1 :=
    fun a ↦ by
      by_cases ha : a = 0
      · subst ha; rw [show (fun o : Option (NonzeroBitVec r) ↦
          o.elim (dotProduct (0 : Fin r → ZMod 2) v₀.1)
            (fun v ↦ dotProduct (0 : Fin r → ZMod 2) v.1)) = 0 from funext fun o ↦ by
          cases o <;> simp]; simp
      · simp only [ha, ↓reduceIte, hammingNorm_option_dotProduct ha (dotProduct a v₀.1)]
        by_cases hd : dotProduct a v₀.1 = 0 <;> simp [hd, add_comm]
  simp_rw [hwt]; have hpos : 0 < 2 ^ (r - 1) := by positivity
  have hsymm : ∀ a : Fin r → ZMod 2, dotProduct a v₀.1 = dotProduct v₀.1 a :=
    fun a ↦ dotProduct_comm a v₀.1
  by_cases hw0 : w = 0
  · subst hw0; rw [show (Finset.univ.filter fun a : Fin r → ZMod 2 ↦
      (if a = 0 then 0 else if dotProduct a v₀.1 = 0 then 2 ^ (r - 1) else 2 ^ (r - 1) + 1) =
        0) = {0} from by
      ext a; by_cases ha : a = 0; · simp [ha]
      by_cases hd : dotProduct a v₀.1 = 0 <;> simp [ha, hd]]; simp
  · simp only [hw0, ↓reduceIte]; by_cases hwh : w = 2 ^ (r - 1)
    · subst hwh; rw [show (Finset.univ.filter fun a : Fin r → ZMod 2 ↦
          (if a = 0 then 0 else if dotProduct a v₀.1 = 0 then 2 ^ (r - 1) else 2 ^ (r - 1) + 1) =
            2 ^ (r - 1)) =
          (Finset.univ.filter fun a : Fin r → ZMod 2 ↦ dotProduct v₀.1 a = 0).erase 0 from by
        ext a; by_cases ha : a = 0; · simp [ha, hpos.ne]
        rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter, hsymm]
        by_cases hd : dotProduct v₀.1 a = 0 <;> simp [ha, hd],
        Finset.card_erase_of_mem (by simp), card_filter_dotProduct_eq v₀.2 0,
        Nat.cast_sub hpos]; simp
    · simp only [hwh, ↓reduceIte]; by_cases hwh1 : w = 2 ^ (r - 1) + 1
      · subst hwh1; rw [show (Finset.univ.filter fun a : Fin r → ZMod 2 ↦
            (if a = 0 then 0 else if dotProduct a v₀.1 = 0 then 2 ^ (r - 1) else 2 ^ (r - 1) + 1) =
              2 ^ (r - 1) + 1) =
            Finset.univ.filter (fun a : Fin r → ZMod 2 ↦ dotProduct v₀.1 a = 1) from by
          ext a; by_cases ha : a = 0; · subst ha; simp
          rw [Finset.mem_filter, Finset.mem_filter, hsymm]
          rcases zmod2_eq_zero_or_one (dotProduct v₀.1 a) with hd | hd <;> simp [ha, hd],
          card_filter_dotProduct_eq v₀.2 1]; simp
      · simp only [hwh1, ↓reduceIte]; rw [show (Finset.univ.filter fun a : Fin r → ZMod 2 ↦
          (if a = 0 then 0 else if dotProduct a v₀.1 = 0 then 2 ^ (r - 1) else 2 ^ (r - 1) + 1) =
            w) = ∅ from by
          ext a; by_cases ha : a = 0; · simp [ha, Ne.symm hw0]
          by_cases hd : dotProduct a v₀.1 = 0 <;> simp [ha, hd, Ne.symm hwh, Ne.symm hwh1]]; simp

/-- Homogeneous bivariate transform polynomial `\AA'_{C_2}(x, y)` of `linearTypeBCode r v₀`. -/
theorem weightTransformPoly_linearTypeBCode {r : ℕ} (hr : 1 ≤ r) (v₀ : NonzeroBitVec r) :
    weightTransformPoly (linearTypeBCode r v₀ : Set (Option (NonzeroBitVec r) → ZMod 2)) =
      MvPolynomial.X 0 ^ (2 ^ r) +
        MvPolynomial.C ((2 ^ (r - 1) : ℚ) - 1) * MvPolynomial.X 0 ^ (2 ^ (r - 1)) *
          MvPolynomial.X 1 ^ (2 ^ (r - 1)) +
        MvPolynomial.C (2 ^ (r - 1) : ℚ) * MvPolynomial.X 0 ^ (2 ^ (r - 1) - 1) *
          MvPolynomial.X 1 ^ (2 ^ (r - 1) + 1) := by
  rw [weightTransformPoly_def, card_option_nonzeroBitVec]
  have h2pow := pow_two_eq_two_mul_pred hr; have hpos : 0 < 2 ^ (r - 1) := by positivity
  let s : Finset ℕ := {0, 2 ^ (r - 1), 2 ^ (r - 1) + 1}
  rw [← Finset.sum_subset (s₁ := s) (fun w hw ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Finset.mem_range]; rcases hw with rfl | rfl | rfl <;> omega)]
  · rw [Finset.sum_insert (by simp [hpos.ne]),
      Finset.sum_pair (by omega : 2 ^ (r - 1) ≠ 2 ^ (r - 1) + 1)]
    simp only [weightTransform_linearTypeBCode r v₀, ↓reduceIte, hpos.ne',
      show 2 ^ (r - 1) + 1 ≠ 0 by omega, show 2 ^ (r - 1) + 1 ≠ 2 ^ (r - 1) by omega,
      tsub_zero, map_one, one_mul, pow_zero, mul_one,
      show 2 ^ r - 2 ^ (r - 1) = 2 ^ (r - 1) by omega,
      show 2 ^ r - (2 ^ (r - 1) + 1) = 2 ^ (r - 1) - 1 by omega]; ring
  · intro w _ hws; simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hws
    simp [weightTransform_linearTypeBCode r v₀, hws.1, hws.2.1, hws.2.2]

/-- **Example 2, Part 2**. -/
theorem ex_linearNP1CCcontinued_typeB {r : ℕ} (hr : 1 ≤ r) (v₀ : NonzeroBitVec r) :
    Polynomial.map (Int.castRingHom ℚ)
        (linearTypeBCode r v₀ : Set (Option (NonzeroBitVec r) → ZMod 2)).weightPolynomial =
      typeBWeightPoly (2 ^ r) := by
  have hcard := linearNP1CC_card_div (natCard_linearTypeBCode r v₀)
  have h2pow := pow_two_eq_two_mul_pred hr
  rw [weightPolynomial_eq_weightTransformPolynomial, weightTransformPoly_linearTypeBCode hr v₀,
    card_option_nonzeroBitVec, typeBWeightPoly_def, hcard, show 2 ^ r / 2 = 2 ^ (r - 1) by omega,
    Algebra.smul_def, Polynomial.algebraMap_eq]
  simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq, map_sub, map_one,
    Nat.cast_pow, Nat.cast_ofNat]
  have hne_half : ((2 : ℚ) ^ (r - 1)) ≠ 0 := by positivity
  have h2r_rat : ((2 : ℚ) ^ r) = 2 * (2 : ℚ) ^ (r - 1) := by exact_mod_cast h2pow
  have hc1_poly : Polynomial.C ((2 : ℚ) ^ r)⁻¹ * (Polynomial.C 2 ^ (r - 1) - 1) =
      Polynomial.C (1 / 2 - ((2 : ℚ) ^ r)⁻¹) := by
    rw [← map_pow, ← map_one Polynomial.C, ← map_sub, ← Polynomial.C_mul]
    congr 1; rw [h2r_rat]; field_simp [hne_half]
  have hc2_poly : Polynomial.C ((2 : ℚ) ^ r)⁻¹ * Polynomial.C 2 ^ (r - 1) =
      Polynomial.C (1 / 2 : ℚ) := by
    rw [← map_pow, ← Polynomial.C_mul]; congr 1; rw [h2r_rat]; field_simp [hne_half]
  rw [show Polynomial.C ((2 : ℚ) ^ r)⁻¹ * ((1 + Polynomial.X) ^ 2 ^ r +
      (Polynomial.C 2 ^ (r - 1) - 1) * (1 + Polynomial.X) ^ 2 ^ (r - 1) *
        (1 - Polynomial.X) ^ 2 ^ (r - 1) +
      Polynomial.C 2 ^ (r - 1) * (1 + Polynomial.X) ^ (2 ^ (r - 1) - 1) *
        (1 - Polynomial.X) ^ (2 ^ (r - 1) + 1)) =
    Polynomial.C ((2 : ℚ) ^ r)⁻¹ * (1 + Polynomial.X) ^ 2 ^ r +
      (Polynomial.C ((2 : ℚ) ^ r)⁻¹ * (Polynomial.C 2 ^ (r - 1) - 1)) *
        (1 + Polynomial.X) ^ 2 ^ (r - 1) * (1 - Polynomial.X) ^ 2 ^ (r - 1) +
      (Polynomial.C ((2 : ℚ) ^ r)⁻¹ * Polynomial.C 2 ^ (r - 1)) *
        (1 + Polynomial.X) ^ (2 ^ (r - 1) - 1) * (1 - Polynomial.X) ^ (2 ^ (r - 1) + 1) by ring,
    hc1_poly, hc2_poly]
  simp only [map_sub]
end LinearNP1CCContinued

section ExternalDistance
variable {ι : Type*} [Fintype ι]

private lemma card_filter_dist_one_add_two {C : Set (ι → ZMod 2)} (x : ι → ZMod 2) :
    (let _ := Classical.propDecidable; if x ∈ C then 1 else 0) +
        ((Set.toFinite C).toFinset.filter fun c ↦ hammingDist c x = 1).card +
        ((Set.toFinite C).toFinset.filter fun c ↦ hammingDist c x = 2).card =
      Nat.card ↥((hammingBall x 2 : Set (ι → ZMod 2)) ∩ C) := by
  classical
  let CF := (Set.toFinite C).toFinset
  have hset : ((hammingBall x 2 : Set (ι → ZMod 2)) ∩ C) =
      ((hammingBall x 2 ∩ CF : Finset (ι → ZMod 2)) : Set (ι → ZMod 2)) := by
    ext y; simp [CF]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]; simp_rw [Finset.card_filter]
  have h1 : (hammingBall x 2 ∩ CF).card =
      ∑ c ∈ CF, if hammingDist c x ≤ 2 then 1 else 0 := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [mem_hammingBall, hammingDist_comm]
  have h0 : (if x ∈ C then 1 else 0) = ∑ c ∈ CF, if hammingDist c x = 0 then 1 else 0 := by
    simp_rw [hammingDist_eq_zero]; rw [Finset.sum_ite_eq']; simp [CF]
  rw [h1, h0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; generalize hammingDist c x = d
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | rfl | hd <;>
    [decide; decide; decide;
      simp [show ¬ d ≤ 2 by omega, show d ≠ 0 by omega, show d ≠ 1 by omega, show d ≠ 2 by omega]]

/-- **External distance bound for NP1CCs**. -/
theorem thm_externaldistance {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) :
    (∀ w, distTransform C w ≠ 0 →
      w = 0 ∨ w = Fintype.card ι / 2 ∨ w = Fintype.card ι / 2 + 1) ∧ externalDist C ≤ 2 := by
  classical
  let n : ℕ := Fintype.card ι
  have hn_even : 2 * (n / 2) = n := by obtain ⟨k, hk⟩ := hC.even_card; dsimp [n]; omega
  let P : BoolPolyRing ι ℚ :=
    ((n / 2 : ℕ) : ℚ) • 1 + elemSymmBoolPoly ι ℚ 1 + elemSymmBoolPoly ι ℚ 2
  have hprod_eq : (codeGenFun C : BoolPolyRing ι ℚ) * P =
      (((n / 2 : ℕ) : ℚ) + 1) • ∑ v : ι → ZMod 2, boolMonomial v := by
    rw [eq_sum_boolCoeff_smul_boolMonomial ((codeGenFun C : BoolPolyRing ι ℚ) * P), Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmul : (codeGenFun C : BoolPolyRing ι ℚ) * P =
        ((n / 2 : ℕ) : ℚ) • (codeGenFun C : BoolPolyRing ι ℚ) +
          (codeGenFun C : BoolPolyRing ι ℚ) * elemSymmBoolPoly ι ℚ 1 +
          (codeGenFun C : BoolPolyRing ι ℚ) * elemSymmBoolPoly ι ℚ 2 := by
      dsimp [P]; rw [mul_add, mul_add, mul_smul_comm, mul_one]
    have hcg : boolCoeff (codeGenFun C : BoolPolyRing ι ℚ) x = if x ∈ C then 1 else 0 := by
      rw [codeGenFun_def, boolCoeff_sum]; simp_rw [boolCoeff_boolMonomial]
      rw [Finset.sum_ite_eq']; simp
    rw [show boolCoeff ((codeGenFun C : BoolPolyRing ι ℚ) * P) x = ((n / 2 : ℕ) : ℚ) + 1 from by
      rw [hmul, boolCoeff_add, boolCoeff_add, boolCoeff_smul, hcg,
        boolCoeff_codeGenFun_mul_elemSymmBoolPoly, boolCoeff_codeGenFun_mul_elemSymmBoolPoly]
      have hcount := card_filter_dist_one_add_two (C := C) x; dsimp only at hcount
      by_cases hx : x ∈ C
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h] at hcount ⊢
        rw [thm_adjacent_codewords hC hx] at hcount
        have h12 : (((Set.toFinite C).toFinset.filter fun c ↦ hammingDist c x = 1).card : ℚ) +
            (((Set.toFinite C).toFinset.filter fun c ↦ hammingDist c x = 2).card : ℚ) = 1 := by
          exact_mod_cast (by omega :
            ((Set.toFinite C).toFinset.filter fun c ↦ hammingDist c x = 1).card +
              ((Set.toFinite C).toFinset.filter fun c ↦ hammingDist c x = 2).card = 1)
        linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx] at hcount ⊢
        rw [thm_radius2 hC hx] at hcount
        have h12 : (((Set.toFinite C).toFinset.filter fun c ↦ hammingDist c x = 1).card : ℚ) +
            (((Set.toFinite C).toFinset.filter fun c ↦ hammingDist c x = 2).card : ℚ) =
              ((n / 2 : ℕ) : ℚ) + 1 := by
          exact_mod_cast (by dsimp [n] at *; omega :
            ((Set.toFinite C).toFinset.filter fun c ↦ hammingDist c x = 1).card +
              ((Set.toFinite C).toFinset.filter fun c ↦ hammingDist c x = 2).card = n / 2 + 1)
        linarith]
  have hsupp : ∀ w, distTransform C w ≠ 0 → w = 0 ∨ w = n / 2 ∨ w = n / 2 + 1 := by
    intro w hw_nz; by_cases hw0 : w = 0; · exact Or.inl hw0
    right
    obtain ⟨u, hu_mem, hu_char⟩ : ∃ u ∈ hammingSphere (0 : ι → ZMod 2) w,
        boolChar (R := ℚ) u (codeGenFun C) ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_nz ((distTransform_eq_zero_iff C w).mpr hall)
    have hwu : hammingNorm u = w := by simpa [mem_hammingSphere] using hu_mem
    have hu_ne : u ≠ 0 := fun h0 ↦ hw0 (by simpa [h0] using hwu.symm)
    have hle_n : w ≤ n := hwu ▸ hammingNorm_le_card_fintype
    have hchar_zero : boolChar (R := ℚ) u ((codeGenFun C : BoolPolyRing ι ℚ) * P) = 0 := by
      rw [hprod_eq, map_smul, boolChar_sum_univ,
        ite_eq_right_iff.mpr fun h ↦ absurd h hu_ne, smul_zero]
    have hP_zero : boolChar (R := ℚ) u P = 0 :=
      (mul_eq_zero.mp (by rwa [map_mul] at hchar_zero)).resolve_left hu_char
    dsimp [P] at hP_zero
    rw [map_add, map_add, map_smul, map_one, smul_eq_mul, mul_one,
      boolChar_elemSymmBoolPoly, boolChar_elemSymmBoolPoly, hwu] at hP_zero
    change ((n / 2 : ℕ) : ℚ) + (TauCeti.krawtchouk 2 n 1 w : ℚ) +
      (TauCeti.krawtchouk 2 n 2 w : ℚ) = 0 at hP_zero
    have hk1 := congrArg (Int.cast : ℤ → ℚ) (TauCeti.krawtchouk_two_one hle_n)
    have hk2 := congrArg (Int.cast : ℤ → ℚ) (TauCeti.two_mul_krawtchouk_two_two hle_n)
    push_cast at hk1 hk2
    have hn_rat : (n : ℚ) = 2 * ((n / 2 : ℕ) : ℚ) := by exact_mod_cast hn_even.symm
    have hquad : (4 : ℚ) * ((w : ℚ) - ((n / 2 : ℕ) : ℚ)) *
        ((w : ℚ) - ((n / 2 : ℕ) : ℚ) - 1) = 0 := by
      have h2P : 2 * ((n / 2 : ℕ) : ℚ) + 2 * (TauCeti.krawtchouk 2 n 1 w : ℚ) +
          2 * (TauCeti.krawtchouk 2 n 2 w : ℚ) = 0 := by linarith
      rw [hk1, hk2, hn_rat] at h2P
      have hid : 2 * ((n / 2 : ℕ) : ℚ) + 2 * (2 * ((n / 2 : ℕ) : ℚ) - 2 * (w : ℚ)) +
          ((2 * ((n / 2 : ℕ) : ℚ) - 2 * (w : ℚ)) ^ 2 - 2 * ((n / 2 : ℕ) : ℚ)) =
        (4 : ℚ) * ((w : ℚ) - ((n / 2 : ℕ) : ℚ)) * ((w : ℚ) - ((n / 2 : ℕ) : ℚ) - 1) := by ring
      linarith
    rcases mul_eq_zero.mp hquad with hleft | hright
    · exact Or.inl (by exact_mod_cast (by linarith : (w : ℚ) = ((n / 2 : ℕ) : ℚ)))
    · exact Or.inr (by exact_mod_cast (by push_cast; linarith : (w : ℚ) = ((n / 2 + 1 : ℕ) : ℚ)))
  refine ⟨hsupp, ?_⟩; rw [externalDist_def]
  exact (Finset.card_le_card (s := (Finset.range (n + 1)).filter
      fun i ↦ i ≠ 0 ∧ distTransform C i ≠ 0) (t := {n / 2, n / 2 + 1}) fun w hw ↦ by
    obtain ⟨_, hw0, hwnz⟩ := Finset.mem_filter.mp hw
    rcases hsupp w hwnz with rfl | h1 | h2 <;> [exact absurd rfl hw0; simp [h1]; simp [h2]]).trans
    (Finset.card_insert_le _ _)

/-- For any NP1CC `C`, `weightTransform C w = 0` outside
`{0, Fintype.card ι / 2, Fintype.card ι / 2 + 1}`. -/
theorem weightTransform_eq_zero_of_ne_np1cc {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) {w : ℕ}
    (hw0 : w ≠ 0) (hwh : w ≠ Fintype.card ι / 2) (hwh1 : w ≠ Fintype.card ι / 2 + 1) :
    weightTransform C w = 0 := by
  by_contra hnz
  rcases (thm_externaldistance hC).1 w (support_weightTransform_subset hnz) with h | h | h <;>
    [exact hw0 h; exact hwh h; exact hwh1 h]
end ExternalDistance

section SolutionAndTableCases
variable {ι : Type*} [Fintype ι]

private lemma sum_weightTransform_krawtchouk_np1cc {T : Set (ι → ZMod 2)} (hT : IsNP1CC T)
    (k : ℕ) :
    ∑ i ∈ Finset.range (Fintype.card ι + 1),
        weightTransform T i * (TauCeti.krawtchouk 2 (Fintype.card ι) k i : ℚ) =
      (TauCeti.krawtchouk 2 (Fintype.card ι) k 0 : ℚ) +
        weightTransform T (Fintype.card ι / 2) *
          (TauCeti.krawtchouk 2 (Fintype.card ι) k (Fintype.card ι / 2) : ℚ) +
        weightTransform T (Fintype.card ι / 2 + 1) *
          (TauCeti.krawtchouk 2 (Fintype.card ι) k (Fintype.card ι / 2 + 1) : ℚ) := by
  let n := Fintype.card ι; have hn2 : 2 ≤ n := hT.two_le_card; have hh_pos : 0 < n / 2 := by omega
  let s : Finset ℕ := {0, n / 2, n / 2 + 1}
  rw [← Finset.sum_subset (s₁ := s) (fun w hw ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Finset.mem_range]; rcases hw with rfl | rfl | rfl <;> omega)]
  · rw [Finset.sum_insert (by simp [hh_pos.ne]),
      Finset.sum_pair (by omega : n / 2 ≠ n / 2 + 1), weightTransform_zero hT.nonempty, one_mul,
      ← add_assoc]
  · intro w _ hws; simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hws
    rw [weightTransform_eq_zero_of_ne_np1cc hT hws.1 hws.2.1 hws.2.2, zero_mul]

private lemma card_div_two_pow_np1cc {T : Set (ι → ZMod 2)} (hT : IsNP1CC T) :
    (Nat.card T : ℚ) / (2 : ℚ) ^ Fintype.card ι = (Fintype.card ι : ℚ)⁻¹ := by
  have hmul := congrArg (Nat.cast : ℕ → ℚ) hT.card_mul_eq_two_pow; push_cast at hmul
  have hn_ne : (Fintype.card ι : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  have hc_ne : (Nat.card T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hT.natCard_pos.ne'
  rw [← hmul]; field_simp [hn_ne, hc_ne]

/-- **Second equation of `\label{eq:solution}`**: `A'_{n/2 + 1} = (n / 2) * (1 - A_1)`. -/
theorem weightTransform_np1cc_half_add_one {T : Set (ι → ZMod 2)} (hT : IsNP1CC T) :
    weightTransform T (Fintype.card ι / 2 + 1) =
      (Fintype.card ι : ℚ) / 2 * (1 - (T.weightDistribution 1 : ℚ)) := by
  let n := Fintype.card ι; have hn2 : 2 ≤ n := hT.two_le_card
  have hn_even : 2 * (n / 2) = n := by obtain ⟨k, hk⟩ := hT.even_card; dsimp [n]; omega
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  have hn_rat : (n : ℚ) = 2 * ((n / 2 : ℕ) : ℚ) := by exact_mod_cast hn_even.symm
  have hA1 := weightDistribution_eq_sum_weightTransform T (by omega : 1 ≤ n)
  rw [card_div_two_pow_np1cc hT, sum_weightTransform_krawtchouk_np1cc hT 1] at hA1
  have hk1 : ∀ m ≤ n, (TauCeti.krawtchouk 2 n 1 m : ℚ) = n - 2 * m := fun m hm ↦ by
    exact_mod_cast TauCeti.krawtchouk_two_one hm
  rw [hk1 0 (Nat.zero_le n), hk1 (n / 2) (by omega), hk1 (n / 2 + 1) (by omega)] at hA1
  have h1_mul := congrArg ((n : ℚ) * ·) hA1
  rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul] at h1_mul
  push_cast at h1_mul; rw [hn_rat] at h1_mul; dsimp [n] at hn_rat h1_mul; rw [hn_rat]; linarith

/-- **First equation of `\label{eq:solution}`**: `A'_{n/2} = n * A_0 - (n / 2) * (1 - A_1) - 1`. -/
theorem weightTransform_np1cc_half {T : Set (ι → ZMod 2)} (hT : IsNP1CC T) :
    weightTransform T (Fintype.card ι / 2) =
      (Fintype.card ι : ℚ) * (T.weightDistribution 0 : ℚ) -
        (Fintype.card ι : ℚ) / 2 * (1 - (T.weightDistribution 1 : ℚ)) - 1 := by
  let n := Fintype.card ι; have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  have hA0 := weightDistribution_eq_sum_weightTransform T (Nat.zero_le n)
  rw [card_div_two_pow_np1cc hT, sum_weightTransform_krawtchouk_np1cc hT 0] at hA0
  simp only [TauCeti.krawtchouk_zero, Int.cast_one, mul_one] at hA0
  have h0_mul := congrArg ((n : ℚ) * ·) hA0
  rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul] at h0_mul
  rw [weightTransform_np1cc_half_add_one hT] at h0_mul; dsimp [n] at h0_mul; linarith

private lemma weightDistribution_zero_translateCode (e : ι → ZMod 2) (S : Set (ι → ZMod 2))
    [DecidablePred (· ∈ S)] :
    (translateCode e S).weightDistribution 0 = if e ∈ S then 1 else 0 := by
  by_cases he : e ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
    exact Set.weightDistribution_zero
      (mem_translateCode.mpr (by simpa [zmod2_pi_add_self] using he))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]; by_contra hnz
    obtain ⟨x, hx, hwx⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hnz
    rw [hammingNorm_eq_zero] at hwx; subst hwx; exact he (by simpa using mem_translateCode.mp hx)

private lemma natCard_ball_one_eq_weightDist_zero_add_one (e : ι → ZMod 2) (S : Set (ι → ZMod 2)) :
    Nat.card ↥((hammingBall e 1 : Set (ι → ZMod 2)) ∩ S) =
      (translateCode e S).weightDistribution 0 + (translateCode e S).weightDistribution 1 := by
  classical
  let T := translateCode e S
  have himg : (e + ·) '' ((hammingBall (0 : ι → ZMod 2) 1 : Set (ι → ZMod 2)) ∩ T) =
      (hammingBall e 1 : Set (ι → ZMod 2)) ∩ S := by
    ext y; simp only [T, Set.mem_image, Set.mem_inter_iff, Finset.mem_coe, mem_hammingBall,
      mem_translateCode, hammingDist_zero_left]
    exact ⟨fun ⟨z, ⟨hz, hzeC⟩, hy⟩ ↦ ⟨by
        rw [← hy, hammingDist_zmod2_eq_hammingNorm_add, zmod2_pi_add_cancel_left]; exact hz,
        hy ▸ hzeC⟩,
      fun ⟨hye, hyC⟩ ↦ ⟨e + y, ⟨by rwa [← hammingDist_zmod2_eq_hammingNorm_add],
        by simpa [zmod2_pi_add_cancel_left] using hyC⟩, zmod2_pi_add_cancel_left e y⟩⟩
  rw [← himg, Nat.card_image_of_injective (add_right_injective e)]
  have hset : ((hammingBall (0 : ι → ZMod 2) 1 : Set (ι → ZMod 2)) ∩ T) =
      ((hammingBall (0 : ι → ZMod 2) 1 ∩ (Set.toFinite T).toFinset :
        Finset (ι → ZMod 2)) : Set (ι → ZMod 2)) := by
    ext x; simp only [Set.mem_inter_iff, Finset.coe_inter, Finset.mem_coe, Set.Finite.mem_toFinset]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Set.weightDistribution_eq_card_filter (Set.toFinite T),
    Set.weightDistribution_eq_card_filter (Set.toFinite T), Finset.inter_comm,
    ← Finset.filter_mem_eq_inter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [mem_hammingBall, hammingDist_zero_left]; generalize hammingNorm x = d
  rcases (by omega : d = 0 ∨ d = 1 ∨ 2 ≤ d) with rfl | rfl | hd <;>
    [decide; decide; simp [show ¬ d ≤ 1 by omega, show d ≠ 0 by omega, show d ≠ 1 by omega]]

/-- **Table 1**: complete four-case classification of `(A_0, A_1)`,
`A'_{n/2}`, `A'_{n/2 + 1}`, and admissible NP1CC types for `T = translateCode e C`. -/
theorem tableCases_A0_A1 {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) (e : ι → ZMod 2) :
    let T := translateCode e C; let n := Fintype.card ι
    let b := Nat.card ↥((hammingBall e 1 : Set (ι → ZMod 2)) ∩ C)
    ((e ∈ C ∧ b = 2) ∨ (e ∈ C ∧ b = 1) ∨ (e ∉ C ∧ b = 2) ∨ (e ∉ C ∧ b = 1)) ∧
    (e ∈ C ∧ b = 2 → T.weightDistribution 0 = 1 ∧ T.weightDistribution 1 = 1 ∧
      weightTransform T (n / 2) = (n : ℚ) - 1 ∧ weightTransform T (n / 2 + 1) = 0 ∧
      (IsTypeA C ∨ IsTypeC C)) ∧
    (e ∈ C ∧ b = 1 → T.weightDistribution 0 = 1 ∧ T.weightDistribution 1 = 0 ∧
      weightTransform T (n / 2) = (n : ℚ) / 2 - 1 ∧ weightTransform T (n / 2 + 1) = (n : ℚ) / 2 ∧
      (IsTypeB C ∨ IsTypeC C)) ∧
    (e ∉ C ∧ b = 2 → T.weightDistribution 0 = 0 ∧ T.weightDistribution 1 = 2 ∧
      weightTransform T (n / 2) = (n : ℚ) / 2 - 1 ∧
      weightTransform T (n / 2 + 1) = -((n : ℚ) / 2) ∧ (IsTypeB C ∨ IsTypeC C)) ∧
    (e ∉ C ∧ b = 1 → T.weightDistribution 0 = 0 ∧ T.weightDistribution 1 = 1 ∧
      weightTransform T (n / 2) = -1 ∧ weightTransform T (n / 2 + 1) = 0 ∧
      (IsTypeA C ∨ IsTypeB C ∨ IsTypeC C)) := by
  classical
  intro T n b; have hT : IsNP1CC T := (isNP1CC_translateCode_iff e C).mpr hC
  have hb_sum : b = T.weightDistribution 0 + T.weightDistribution 1 :=
    natCard_ball_one_eq_weightDist_zero_add_one e C
  have hb_ge1 : 1 ≤ b := by
    obtain ⟨c, hcC, hec⟩ := (coveringRadius_le_iff hC.nonempty).mp hC.coveringRadius_le_one e
    have hc_mem : c ∈ ((hammingBall e 1 : Set (ι → ZMod 2)) ∩ C) :=
      ⟨mem_hammingBall.mpr (by simpa [hammingDist_comm] using mem_hammingBall.mp hec), hcC⟩
    have hpos : 0 < b := @Nat.card_pos _ ⟨c, hc_mem⟩ _; omega
  have hb_12 : b = 1 ∨ b = 2 := by have := (thm_covered_twice hC).2 e; omega
  have hh_raw := weightTransform_np1cc_half hT
  have hh1_raw := weightTransform_np1cc_half_add_one hT
  have hsol : ∀ a0 a1 : ℕ, T.weightDistribution 0 = a0 → T.weightDistribution 1 = a1 →
      weightTransform T (n / 2) = (n : ℚ) * a0 - (n : ℚ) / 2 * (1 - a1) - 1 ∧
        weightTransform T (n / 2 + 1) = (n : ℚ) / 2 * (1 - a1) := fun a0 a1 h0 h1 ↦ by
    dsimp [n]; rw [h0, h1] at hh_raw; rw [h1] at hh1_raw; exact ⟨hh_raw, hh1_raw⟩
  have hA0_eq : T.weightDistribution 0 = if e ∈ C then 1 else 0 :=
    weightDistribution_zero_translateCode e C
  refine ⟨by by_cases he : e ∈ C <;> rcases hb_12 with h | h <;> [exact Or.inr (Or.inl ⟨he, h⟩);
      exact Or.inl ⟨he, h⟩; exact Or.inr (Or.inr (Or.inr ⟨he, h⟩));
      exact Or.inr (Or.inr (Or.inl ⟨he, h⟩))], ?_, ?_, ?_, ?_⟩
  · rintro ⟨he, hb2⟩; have hA0 : T.weightDistribution 0 = 1 := by simp [hA0_eq, he]
    have hA1 : T.weightDistribution 1 = 1 := by omega
    obtain ⟨s0, s1⟩ := hsol 1 1 hA0 hA1
    refine ⟨hA0, hA1, by push_cast at s0; linarith, by push_cast at s1; linarith, ?_⟩
    rcases (covered_twice_iff_isMidword_or_typeI hC e).mp hb2 with hm | ⟨_, _, hI⟩
    · exact absurd he hm.notMem
    · rcases isTypeA_or_isTypeB_or_isTypeC hC with hA | hB | hTC
      · exact Or.inl hA
      · exfalso; have := hB.hammingDist_eq_two hI.isPartner; have := hI.2; omega
      · exact Or.inr hTC
  · rintro ⟨he, hb1⟩; have hA0 : T.weightDistribution 0 = 1 := by simp [hA0_eq, he]
    have hA1 : T.weightDistribution 1 = 0 := by omega
    obtain ⟨s0, s1⟩ := hsol 1 0 hA0 hA1
    refine ⟨hA0, hA1, by push_cast at s0; linarith, by push_cast at s1; linarith, ?_⟩
    rcases isTypeA_or_isTypeB_or_isTypeC hC with hA | hB | hTC
    · exact absurd ((covered_twice_iff_isMidword_or_typeI hC e).mpr
        (Or.inr ⟨partner C e, (partner_spec hC he).2.1,
          ⟨partner_spec hC he, hA.hammingDist_eq_one (partner_spec hC he)⟩⟩)) (by omega)
    · exact Or.inl hB
    · exact Or.inr hTC
  · rintro ⟨he, hb2⟩; have hA0 : T.weightDistribution 0 = 0 := by simp [hA0_eq, he]
    have hA1 : T.weightDistribution 1 = 2 := by omega
    obtain ⟨s0, s1⟩ := hsol 0 2 hA0 hA1
    refine ⟨hA0, hA1, by push_cast at s0; linarith, by push_cast at s1; linarith, ?_⟩
    obtain ⟨_, _, hII, _⟩ := (isMidword_iff_exists_typeIIPair hC e).mp ⟨he, hb2⟩
    rcases isTypeA_or_isTypeB_or_isTypeC hC with hA | hB | hTC
    · exfalso; have := hA.hammingDist_eq_one hII.isPartner; have := hII.2; omega
    · exact Or.inl hB
    · exact Or.inr hTC
  · rintro ⟨he, hb1⟩; have hA0 : T.weightDistribution 0 = 0 := by simp [hA0_eq, he]
    have hA1 : T.weightDistribution 1 = 1 := by omega
    obtain ⟨s0, s1⟩ := hsol 0 1 hA0 hA1
    exact ⟨hA0, hA1, by push_cast at s0; linarith, by push_cast at s1; linarith,
      isTypeA_or_isTypeB_or_isTypeC hC⟩

/-- **Realizability of all four Table 1 rows across Types A, B, C**. -/
theorem tableCases_realization {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) :
    (IsTypeA C ∨ IsTypeC C →
      ∃ e ∈ C, Nat.card ↥((hammingBall e 1 : Set (ι → ZMod 2)) ∩ C) = 2) ∧
    (IsTypeB C ∨ IsTypeC C →
      ∃ e ∈ C, Nat.card ↥((hammingBall e 1 : Set (ι → ZMod 2)) ∩ C) = 1) ∧
    (IsTypeB C ∨ IsTypeC C →
      ∃ e ∉ C, Nat.card ↥((hammingBall e 1 : Set (ι → ZMod 2)) ∩ C) = 2) ∧
    (2 < Fintype.card ι →
      ∃ e ∉ C, Nat.card ↥((hammingBall e 1 : Set (ι → ZMod 2)) ∩ C) = 1) := by
  classical
  have hexII_of : IsTypeB C ∨ IsTypeC C → ∃ c c', IsTypeIIPair C c c' := fun hBC ↦ by
    rcases hBC with hB | hTC
    · obtain ⟨c, c', hp⟩ := hC.exists_isPartner; exact ⟨c, c', hp, hB.hammingDist_eq_two hp⟩
    · exact (isTypeC_iff_exists_typeI_and_typeII.mp hTC).2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hAC
    obtain ⟨c, c', hI⟩ : ∃ c c', IsTypeIPair C c c' := by
      rcases hAC with hA | hTC
      · obtain ⟨c, c', hp⟩ := hC.exists_isPartner; exact ⟨c, c', hp, hA.hammingDist_eq_one hp⟩
      · exact (isTypeC_iff_exists_typeI_and_typeII.mp hTC).2.1
    exact ⟨c, hI.1.1, (covered_twice_iff_isMidword_or_typeI hC c).mpr (Or.inr ⟨c', hI.1.2.1, hI⟩)⟩
  · intro hBC
    obtain ⟨c, c', hII⟩ := hexII_of hBC; refine ⟨c, hII.1.1, ?_⟩
    rcases (tableCases_A0_A1 hC c).1 with ⟨_, hb2⟩ | ⟨_, hb1⟩ | ⟨hc_not, _⟩ | ⟨hc_not, _⟩
    · exfalso; rcases (covered_twice_iff_isMidword_or_typeI hC c).mp hb2 with hm | ⟨d, _, hI⟩
      · exact hm.notMem hII.1.1
      · have hd_c' : d = c' := ((isPartner_iff_eq_partner hC hII.1.1).mp hI.isPartner).trans
          ((isPartner_iff_eq_partner hC hII.1.1).mp hII.isPartner).symm
        rw [hd_c'] at hI; have := hI.2; have := hII.2; omega
    · exact hb1
    · exact absurd hII.1.1 hc_not
    · exact absurd hII.1.1 hc_not
  · intro hBC
    obtain ⟨c, c', hII⟩ := hexII_of hBC
    have hd2 : hammingNorm (c + c') = 2 := by
      rw [← hammingDist_zmod2_eq_hammingNorm_add]; exact hII.2
    obtain ⟨i₁, i₂, _, hsum⟩ := eq_single_add_single_of_hammingNorm_eq_two hd2
    let e : ι → ZMod 2 := c + Pi.single i₁ 1
    have hc' : c' = c + (Pi.single i₁ 1 + Pi.single i₂ 1) := by
      have h' := congrArg (c + ·) hsum; rwa [zmod2_pi_add_cancel_left] at h'
    have he_inter : e ∈ hammingBall c 1 ∩ hammingBall c' 1 := by
      refine Finset.mem_inter.mpr ⟨mem_hammingBall.mpr ?_, mem_hammingBall.mpr ?_⟩
      · rw [hammingDist_zmod2_eq_hammingNorm_add, zmod2_pi_add_cancel_left]
        exact (hammingNorm_single_one i₁).le
      · rw [hc', hammingDist_zmod2_eq_hammingNorm_add, show c + (Pi.single i₁ 1 + Pi.single i₂ 1) +
          e = Pi.single i₂ 1 from by
          dsimp [e]; ext k; simp only [Pi.add_apply]
          generalize c k = a; generalize (Pi.single i₁ (1 : ZMod 2) : ι → ZMod 2) k = b1
          generalize (Pi.single i₂ (1 : ZMod 2) : ι → ZMod 2) k = b2; revert a b1 b2; decide]
        exact (hammingNorm_single_one i₂).le
    have hm : IsMidword C e := (isMidword_iff_exists_typeIIPair hC e).mpr ⟨c, c', hII, he_inter⟩
    exact ⟨e, hm.notMem, hm.card_inter_eq_two⟩
  · intro hn_gt2
    let S₂ : Finset (ι → ZMod 2) :=
      Finset.univ.filter fun x ↦ Nat.card ↥((hammingBall x 1 : Set (ι → ZMod 2)) ∩ C) = 2
    have hS₂_card : S₂.card = Nat.card C := by
      rw [← (thm_covered_twice hC).1, Nat.card_eq_fintype_card, ← Set.toFinset_card]
      congr 1; ext x; simp [S₂]
    have hunion_le : (C.toFinset ∪ S₂).card ≤ 2 * Nat.card C :=
      (Finset.card_union_le C.toFinset S₂).trans
        (by rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, hS₂_card]; omega)
    have huniv_card : (Finset.univ : Finset (ι → ZMod 2)).card = Nat.card C * Fintype.card ι := by
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card,
        ← hC.card_mul_eq_two_pow]
    have hpos_C : 0 < Nat.card C := hC.natCard_pos
    have hlt_univ : (C.toFinset ∪ S₂).card < (Finset.univ : Finset (ι → ZMod 2)).card := by
      rw [huniv_card]; nlinarith
    obtain ⟨e, he_mem⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; omega :
      0 < (Finset.univ \ (C.toFinset ∪ S₂)).card)
    have he_not : e ∉ C.toFinset ∪ S₂ := (Finset.mem_sdiff.mp he_mem).2
    have he_notC : e ∉ C := fun h ↦ he_not (Finset.mem_union_left _ (Set.mem_toFinset.mpr h))
    have he_notS₂ : Nat.card ↥((hammingBall e 1 : Set (ι → ZMod 2)) ∩ C) ≠ 2 := fun h2 ↦
      he_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h2⟩))
    rcases (tableCases_A0_A1 hC e).1 with ⟨heC, _⟩ | ⟨heC, _⟩ | ⟨_, hb2⟩ | ⟨_, hb1⟩ <;>
      [exact absurd heC he_notC; exact absurd heC he_notC; exact absurd hb2 he_notS₂;
        exact ⟨e, he_notC, hb1⟩]
end SolutionAndTableCases

end Papers.arxiv_2405_00258
