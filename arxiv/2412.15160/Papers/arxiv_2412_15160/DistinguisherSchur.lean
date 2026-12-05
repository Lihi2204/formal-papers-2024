module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Couvreur, Rakhi Pratihar, Nihan
   Tanısalı, Ilaria Zappatore, "On the structure of the Schur squares of Twisted Generalized
   Reed-Solomon codes and application to cryptanalysis", arXiv:2412.15160 (v2),
   https://arxiv.org/abs/2412.15160v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15160.DistinguisherPoly

/-!
# Schur-Square Upper Bounds for Quasi-GRS and TGRS Codes

Formalization of `prop:dim_sq_qGRS`, repaired `thm:dimCI2`, and repaired `cor:sq_TGRS`
from Section 4.1 of `arXiv:2412.15160v2` (`One_file.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open TauCeti CodingTheory Polynomial

/-! ### Schur-square bounds for quasi-GRS codes, shortenings, and TGRS codes -/

section QuasiGRSSchurBounds

private theorem two_mul_choose_two_succ (ℓ : ℕ) :
    2 * (ℓ + 1).choose 2 = ℓ * (ℓ + 1) := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have hdvd : 2 ∣ (ℓ + 1) * ℓ := by
    rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + m + 1) * m, by ring⟩
    · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
  rw [mul_comm (ℓ + 1) ℓ] at hdvd ⊢
  omega

private theorem choose_two_succ_eq_div (ℓ : ℕ) :
    (ℓ + 1).choose 2 = ℓ * (ℓ + 1) / 2 := by
  have h := two_mul_choose_two_succ ℓ
  omega

private theorem two_dvd_mul_pred (ℓ : ℕ) : 2 ∣ ℓ * (ℓ - 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · refine ⟨(2 * m + 1) * m, ?_⟩
      rw [Nat.add_sub_cancel]
      ring

private theorem natCast_mul_pred_int (m : ℕ) :
    ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  cases m <;> simp

private theorem two_mul_div_two_mul_pred_int (m : ℕ) :
    ((m * (m - 1) / 2 : ℕ) : ℤ) * 2 = (m : ℤ) * ((m : ℤ) - 1) := by
  rw [← natCast_mul_pred_int m]
  exact_mod_cast Nat.div_mul_cancel (two_dvd_mul_pred m)

private theorem div_two_mul_pred_le {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) :
    ℓ * (ℓ - 1) / 2 ≤ (ℓ + 2) * k - 1 := by
  have h1 : 1 ≤ (ℓ + 2) * k := by nlinarith
  have hdiv : ((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) * 2 = (ℓ : ℤ) * ((ℓ : ℤ) - 1) :=
    two_mul_div_two_mul_pred_int ℓ
  have h2 : (ℓ : ℤ) * ((ℓ : ℤ) - 1) ≤ 2 * (((ℓ + 2) * k - 1 : ℕ) : ℤ) := by
    zify [h1]
    nlinarith [show (ℓ : ℤ) ≤ (k : ℤ) from by exact_mod_cast hℓ,
      show (1 : ℤ) ≤ (k : ℤ) from by exact_mod_cast hk]
  omega

private theorem bound1_identity {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) :
    (2 * k - 1) + ℓ * (k - ℓ) + (ℓ + 1).choose 2 =
      (ℓ + 2) * k - 1 - ℓ * (ℓ - 1) / 2 := by
  set q := ℓ * (ℓ - 1) / 2
  set c := (ℓ + 1).choose 2
  have hc : (c : ℤ) * 2 = (ℓ : ℤ) * ((ℓ : ℤ) + 1) := by
    exact_mod_cast (by rw [mul_comm]; exact two_mul_choose_two_succ ℓ)
  have h1 : 1 ≤ (ℓ + 2) * k := by nlinarith
  have h2k : 1 ≤ 2 * k := by omega
  have hdiv : q ≤ (ℓ + 2) * k - 1 := div_two_mul_pred_le hk hℓ
  have hq : (q : ℤ) * 2 = (ℓ : ℤ) * ((ℓ : ℤ) - 1) := two_mul_div_two_mul_pred_int ℓ
  have hmul : 2 * (((2 * k - 1) + ℓ * (k - ℓ) + c : ℕ) : ℤ) =
      2 * (((ℓ + 2) * k - 1 - q : ℕ) : ℤ) := by
    zify [h2k, hℓ, h1, hdiv]
    nlinarith
  omega

private theorem bound1_int_eq_nat {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) :
    ((ℓ : ℤ) + 2) * (k : ℤ) - 1 - (ℓ : ℤ) * ((ℓ : ℤ) - 1) / 2 =
      (((ℓ + 2) * k - 1 - ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) := by
  have h1 : 1 ≤ (ℓ + 2) * k := by nlinarith
  have hdiv := div_two_mul_pred_le hk hℓ
  have hdiv_int : (ℓ : ℤ) * ((ℓ : ℤ) - 1) / 2 = ((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) := by
    rw [← natCast_mul_pred_int ℓ]
    exact (Int.natCast_ediv (ℓ * (ℓ - 1)) 2).symm
  rw [hdiv_int]
  zify [h1, hdiv]

private theorem bound1_mono_twist {k ℓ' ℓ : ℕ} (hk : 1 ≤ k) (hℓ' : ℓ' ≤ ℓ) (hℓk : ℓ ≤ k) :
    (ℓ' + 2) * k - 1 - ℓ' * (ℓ' - 1) / 2 ≤
      (ℓ + 2) * k - 1 - ℓ * (ℓ - 1) / 2 := by
  set q := ℓ * (ℓ - 1) / 2
  set q' := ℓ' * (ℓ' - 1) / 2
  have h1 : 1 ≤ (ℓ + 2) * k := by nlinarith
  have h1' : 1 ≤ (ℓ' + 2) * k := by nlinarith
  have hdiv : q ≤ (ℓ + 2) * k - 1 := div_two_mul_pred_le hk hℓk
  have hdiv' : q' ≤ (ℓ' + 2) * k - 1 := div_two_mul_pred_le hk (hℓ'.trans hℓk)
  have hq : (q : ℤ) * 2 = (ℓ : ℤ) * ((ℓ : ℤ) - 1) := two_mul_div_two_mul_pred_int ℓ
  have hq' : (q' : ℤ) * 2 = (ℓ' : ℤ) * ((ℓ' : ℤ) - 1) := two_mul_div_two_mul_pred_int ℓ'
  have hdiff : (0 : ℤ) ≤
      ((ℓ : ℤ) - (ℓ' : ℤ)) * (2 * (k : ℤ) - (ℓ : ℤ) - (ℓ' : ℤ) + 1) :=
    mul_nonneg (by omega) (by omega)
  have hz : 2 * (((ℓ' + 2) * k - 1 - q' : ℕ) : ℤ) ≤
      2 * (((ℓ + 2) * k - 1 - q : ℕ) : ℤ) := by
    zify [h1, h1', hdiv, hdiv']
    linarith
  omega

private theorem finrank_sup_le_add {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    (A B : Submodule F E) [FiniteDimensional F A] [FiniteDimensional F B] :
    Module.finrank F (A ⊔ B : Submodule F E) ≤ Module.finrank F A + Module.finrank F B := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

/-- Polynomial-level Schur-square dimension bound for any polynomial `ℓ`-quasi-GRS subspace `P`
of parameter `k ≥ 1`. -/
theorem finrank_squareSubspace_le_of_isPolyQuasiGRS {F : Type*} [Field F] {k ℓ : ℕ}
    {P : Submodule F F[X]} (hk : 1 ≤ k) (hP : IsPolyQuasiGRS k ℓ P) :
    Module.finrank F (Polynomial.squareSubspace P) ≤
      min ((ℓ + 2) * k - 1 - ℓ * (ℓ - 1) / 2)
        (min (k + polyMaxDeg P + ℓ * (ℓ + 1) / 2) (2 * polyMaxDeg P + 1)) := by
  have hfinP : FiniteDimensional F P := hP.finiteDimensional
  have hℓk : ℓ ≤ k := hP.codim_le
  rw [isPolyQuasiGRS_def] at hP
  obtain ⟨P₀, P₁, hsum, hP₀le, hdim₀, hfin₁, hdim₁, _⟩ := hP
  have hfin₀ : FiniteDimensional F P₀ := Submodule.finiteDimensional_of_le hP₀le
  have hP₀dim : Module.finrank F P₀ = k - ℓ := by
    rw [Polynomial.finrank_degreeLT] at hdim₀
    omega
  have hsq_split :
      Polynomial.squareSubspace P =
        Polynomial.squareSubspace P₀ ⊔
          (Polynomial.mulSubspace P₀ P₁ ⊔ Polynomial.squareSubspace P₁) := by
    rw [Polynomial.squareSubspace_def, hsum, Polynomial.mulSubspace_sup_left,
      Polynomial.mulSubspace_sup_right, Polynomial.mulSubspace_sup_right,
      Polynomial.mulSubspace_comm P₁ P₀, ← Polynomial.squareSubspace_def P₀,
      ← Polynomial.squareSubspace_def P₁]
    simp only [sup_assoc]
    rw [← sup_assoc (Polynomial.mulSubspace P₀ P₁), sup_idem]
  have hb1 :
      Module.finrank F (Polynomial.squareSubspace P) ≤
        (ℓ + 2) * k - 1 - ℓ * (ℓ - 1) / 2 := by
    have hsq₀ :
        Module.finrank F (Polynomial.squareSubspace P₀) ≤ 2 * k - 1 := by
      have hle : Polynomial.squareSubspace P₀ ≤ Polynomial.degreeLT F (2 * k - 1) :=
        (Polynomial.squareSubspace_mono hP₀le).trans_eq (Polynomial.squareSubspace_degreeLT hk)
      exact (Submodule.finrank_mono hle).trans_eq (Polynomial.finrank_degreeLT _)
    have hmul :
        Module.finrank F (Polynomial.mulSubspace P₀ P₁) ≤ ℓ * (k - ℓ) := by
      calc
        Module.finrank F (Polynomial.mulSubspace P₀ P₁)
            ≤ Module.finrank F P₀ * Module.finrank F P₁ := Polynomial.finrank_mulSubspace_le P₀ P₁
        _ = (k - ℓ) * ℓ := by rw [hP₀dim, hdim₁]
        _ = ℓ * (k - ℓ) := mul_comm _ _
    have hsq₁ :
        Module.finrank F (Polynomial.squareSubspace P₁) ≤ (ℓ + 1).choose 2 := by
      calc
        Module.finrank F (Polynomial.squareSubspace P₁)
            ≤ (Module.finrank F P₁ + 1).choose 2 := Polynomial.finrank_squareSubspace_le P₁
        _ = (ℓ + 1).choose 2 := by rw [hdim₁]
    have hsup1 :
        Module.finrank F (Polynomial.squareSubspace P) ≤
          Module.finrank F (Polynomial.squareSubspace P₀) +
            Module.finrank F
              ((Polynomial.mulSubspace P₀ P₁ ⊔ Polynomial.squareSubspace P₁ :
                Submodule F F[X])) := by
      rw [hsq_split]
      exact finrank_sup_le_add _ _
    have hsup2 :
        Module.finrank F
            ((Polynomial.mulSubspace P₀ P₁ ⊔ Polynomial.squareSubspace P₁ :
              Submodule F F[X])) ≤
          Module.finrank F (Polynomial.mulSubspace P₀ P₁) +
            Module.finrank F (Polynomial.squareSubspace P₁) :=
      finrank_sup_le_add _ _
    rw [← bound1_identity hk hℓk]
    omega
  have hPmax : P ≤ Polynomial.degreeLT F (polyMaxDeg P + 1) :=
    le_degreeLT_polyMaxDeg_add_one P
  have hb2 :
      Module.finrank F (Polynomial.squareSubspace P) ≤
        k + polyMaxDeg P + ℓ * (ℓ + 1) / 2 := by
    have hmulP : Polynomial.mulSubspace P₀ P ≤ Polynomial.degreeLT F (k + polyMaxDeg P) := by
      calc
        Polynomial.mulSubspace P₀ P
            ≤ Polynomial.mulSubspace (Polynomial.degreeLT F k)
                (Polynomial.degreeLT F (polyMaxDeg P + 1)) :=
              Polynomial.mulSubspace_mono hP₀le hPmax
        _ = Polynomial.degreeLT F (k + (polyMaxDeg P + 1) - 1) :=
              Polynomial.mulSubspace_degreeLT hk (by omega)
        _ = Polynomial.degreeLT F (k + polyMaxDeg P) := by congr 1
    have hsq_le :
        Polynomial.squareSubspace P ≤
          Polynomial.degreeLT F (k + polyMaxDeg P) ⊔ Polynomial.squareSubspace P₁ := by
      rw [hsq_split, Polynomial.squareSubspace_def P₀, ← sup_assoc,
        ← Polynomial.mulSubspace_sup_right, ← hsum]
      exact sup_le_sup_right hmulP _
    have hfin_sup :
        Module.finrank F (Polynomial.squareSubspace P) ≤
          Module.finrank F (Polynomial.degreeLT F (k + polyMaxDeg P)) +
            Module.finrank F (Polynomial.squareSubspace P₁) :=
      (Submodule.finrank_mono hsq_le).trans (finrank_sup_le_add _ _)
    have hsq₁ :
        Module.finrank F (Polynomial.squareSubspace P₁) ≤ ℓ * (ℓ + 1) / 2 := by
      calc
        Module.finrank F (Polynomial.squareSubspace P₁)
            ≤ (Module.finrank F P₁ + 1).choose 2 := Polynomial.finrank_squareSubspace_le P₁
        _ = (ℓ + 1).choose 2 := by rw [hdim₁]
        _ = ℓ * (ℓ + 1) / 2 := choose_two_succ_eq_div ℓ
    rw [Polynomial.finrank_degreeLT] at hfin_sup
    omega
  have hb3 :
      Module.finrank F (Polynomial.squareSubspace P) ≤ 2 * polyMaxDeg P + 1 := by
    have hle : Polynomial.squareSubspace P ≤ Polynomial.degreeLT F (2 * polyMaxDeg P + 1) := by
      calc
        Polynomial.squareSubspace P
            ≤ Polynomial.squareSubspace (Polynomial.degreeLT F (polyMaxDeg P + 1)) :=
              Polynomial.squareSubspace_mono hPmax
        _ = Polynomial.degreeLT F (2 * (polyMaxDeg P + 1) - 1) :=
              Polynomial.squareSubspace_degreeLT (by omega)
        _ = Polynomial.degreeLT F (2 * polyMaxDeg P + 1) := by congr 1
    exact (Submodule.finrank_mono hle).trans_eq (Polynomial.finrank_degreeLT _)
  exact le_min hb1 (le_min hb2 hb3)

/-- Code-level Schur-square dimension bound when `P` is already known to satisfy
`IsPolyQuasiGRS k ℓ P`. -/
theorem finrank_schurSquare_map_of_isPolyQuasiGRS {F ι : Type*} [Field F]
    (α : ι → F) (v : ι → Fˣ) {k ℓ : ℕ} {P : Submodule F F[X]}
    (hk : 1 ≤ k) (hP : IsPolyQuasiGRS k ℓ P) :
    Module.finrank F (schurSquare (P.map (grsFullEvalLinearMap α v))) ≤
      min ((ℓ + 2) * k - 1 - ℓ * (ℓ - 1) / 2)
        (min (k + polyMaxDeg P + ℓ * (ℓ + 1) / 2) (2 * polyMaxDeg P + 1)) := by
  have hfinP : FiniteDimensional F P := hP.finiteDimensional
  have hsub := finrank_squareSubspace_le_of_isPolyQuasiGRS hk hP
  rw [Polynomial.squareSubspace_def] at hsub
  rw [schurSquare_def]
  exact (finrank_schurCode_map_grsFullEvalLinearMap_le α v v P P).trans hsub

/-- **Proposition `prop:dim_sq_qGRS`**: let `C = P.map (grsFullEvalLinearMap α v)` be an
`ℓ`-quasi-GRS code of dimension `k ≥ 1` obtained by evaluation of
`P ≤ degreeLT F (Fintype.card ι)` at injective nodes `α` with maximal degree `d_ℓ = polyMaxDeg P`.
Then `dim (C²)` is bounded by the minimum of `(ℓ + 2) * k - 1 - ℓ * (ℓ - 1) / 2`,
`k + d_ℓ + ℓ * (ℓ + 1) / 2`, and `2 * d_ℓ + 1`. -/
theorem prop_dim_sq_qGRS {F ι : Type*} [Field F] [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (v : ι → Fˣ) {k ℓ : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {P : Submodule F F[X]}
    (hPdeg : P ≤ Polynomial.degreeLT F (Fintype.card ι))
    (hC : IsQuasiGRS α v k ℓ (P.map (grsFullEvalLinearMap α v))) :
    Module.finrank F (schurSquare (P.map (grsFullEvalLinearMap α v))) ≤
      min ((ℓ + 2) * k - 1 - ℓ * (ℓ - 1) / 2)
        (min (k + polyMaxDeg P + ℓ * (ℓ + 1) / 2) (2 * polyMaxDeg P + 1)) := by
  have hP : IsPolyQuasiGRS k ℓ P :=
    (isQuasiGRS_map_grsFullEvalLinearMap_iff hα v hk hPdeg).mp hC
  exact finrank_schurSquare_map_of_isPolyQuasiGRS α v hk1 hP

/-- **Proposition `prop:dim_sq_qGRS` (`ℤ`-valued form)**: confirms non-negativity of the `ℕ`
subtraction `(ℓ + 2) * k - 1 - ℓ * (ℓ - 1) / 2` in `ℤ` and lifts all three bounds to `ℤ`. -/
theorem prop_dim_sq_qGRS_int {F ι : Type*} [Field F] [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (v : ι → Fˣ) {k ℓ : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {P : Submodule F F[X]}
    (hPdeg : P ≤ Polynomial.degreeLT F (Fintype.card ι))
    (hC : IsQuasiGRS α v k ℓ (P.map (grsFullEvalLinearMap α v))) :
    (0 : ℤ) ≤ ((ℓ : ℤ) + 2) * (k : ℤ) - 1 - (ℓ : ℤ) * ((ℓ : ℤ) - 1) / 2 ∧
      (Module.finrank F (schurSquare (P.map (grsFullEvalLinearMap α v))) : ℤ) ≤
        min (((ℓ : ℤ) + 2) * (k : ℤ) - 1 - (ℓ : ℤ) * ((ℓ : ℤ) - 1) / 2)
          (min ((k : ℤ) + (polyMaxDeg P : ℤ) + (ℓ : ℤ) * ((ℓ : ℤ) + 1) / 2)
            (2 * (polyMaxDeg P : ℤ) + 1)) := by
  have hP : IsPolyQuasiGRS k ℓ P :=
    (isQuasiGRS_map_grsFullEvalLinearMap_iff hα v hk hPdeg).mp hC
  have hℓk : ℓ ≤ k := hP.codim_le
  have hnat := finrank_schurSquare_map_of_isPolyQuasiGRS α v hk1 hP
  have h1 : (((ℓ + 2) * k - 1 - ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) =
      ((ℓ : ℤ) + 2) * (k : ℤ) - 1 - (ℓ : ℤ) * ((ℓ : ℤ) - 1) / 2 :=
    (bound1_int_eq_nat hk1 hℓk).symm
  have h2 : ((k + polyMaxDeg P + ℓ * (ℓ + 1) / 2 : ℕ) : ℤ) =
      (k : ℤ) + (polyMaxDeg P : ℤ) + (ℓ : ℤ) * ((ℓ : ℤ) + 1) / 2 := by
    have hdiv : ((ℓ * (ℓ + 1) / 2 : ℕ) : ℤ) = (ℓ : ℤ) * ((ℓ : ℤ) + 1) / 2 := by simp
    rw [Nat.cast_add, Nat.cast_add, hdiv]
  refine ⟨?_, ?_⟩
  · rw [← h1]
    exact Int.natCast_nonneg _
  · have hz : (Module.finrank F (schurSquare (P.map (grsFullEvalLinearMap α v))) : ℤ) ≤
        (((min ((ℓ + 2) * k - 1 - ℓ * (ℓ - 1) / 2)
          (min (k + polyMaxDeg P + ℓ * (ℓ + 1) / 2) (2 * polyMaxDeg P + 1)) : ℕ)) : ℤ) :=
      Int.ofNat_le.mpr hnat
    rw [Nat.cast_min, Nat.cast_min, h1, h2] at hz
    simpa using hz

private theorem card_compl_finset {ι : Type*} [Fintype ι] (I : Finset ι)
    [Fintype ({x : ι | x ∉ I} : Set ι)] :
    Fintype.card ({x : ι | x ∉ I} : Set ι) = Fintype.card ι - I.card := by
  classical
  convert Fintype.card_compl_set (I : Set ι)
  exact (Fintype.card_coe I).symm

/-- **Theorem `thm:dimCI2` (repaired)**: let `C = P.map (grsFullEvalLinearMap α v)` with
`IsPolyQuasiGRS k ℓ P` and `P ≤ degreeLT F (Fintype.card ι)`, and let `I : Finset ι` satisfy
`I.card ≤ k - ℓ` (required by `prop:shorten_qGRS` and for monotonicity of the `ℓ`-bound on
`[ℓ', ℓ]`), `I.card < k`, and `Module.finrank F (shorten C {x | x ∉ I}) = k - I.card`. Then
`I.card ≤ polyMaxDeg P` and `dim (C_I²)` satisfies the shortened three-term bound. -/
theorem thm_dimCI2_repaired {F ι : Type*} [Field F] [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (v : ι → Fˣ) {k ℓ : ℕ} {P : Submodule F F[X]}
    (hPdeg : P ≤ Polynomial.degreeLT F (Fintype.card ι)) (hP : IsPolyQuasiGRS k ℓ P)
    {I : Finset ι} (hI : I.card ≤ k - ℓ) (hIk : I.card < k)
    (hdim : Module.finrank F (shorten (P.map (grsFullEvalLinearMap α v)) {x | x ∉ I}) =
      k - I.card) :
    I.card ≤ polyMaxDeg P ∧
      Module.finrank F (schurSquare (shorten (P.map (grsFullEvalLinearMap α v)) {x | x ∉ I})) ≤
        min ((ℓ + 2) * (k - I.card) - 1 - ℓ * (ℓ - 1) / 2)
          (min (k + polyMaxDeg P - 2 * I.card + ℓ * (ℓ + 1) / 2)
            (2 * (polyMaxDeg P - I.card) + 1)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hℓk : ℓ ≤ k := hP.codim_le
  have hk : k ≤ Fintype.card ι := by
    calc
      k = Module.finrank F P := hP.finrank_eq.symm
      _ ≤ Module.finrank F (Polynomial.degreeLT F (Fintype.card ι)) :=
            Submodule.finrank_mono hPdeg
      _ = Fintype.card ι := Polynomial.finrank_degreeLT _
  have hI_d : I.card ≤ polyMaxDeg P := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
    · rw [polyMaxDeg_eq_of_isPolyQuasiGRS_zero hP]
      omega
    · have hkd := le_polyMaxDeg_of_isPolyQuasiGRS hP hℓpos
      omega
  refine ⟨hI_d, ?_⟩
  let s : Set ι := {x | x ∉ I}
  let α' : s → F := fun j ↦ α j.1
  let v' : s → Fˣ := shortenGRSMultiplier hα v I
  have hα' : Function.Injective α' := fun a b hab ↦ Subtype.ext (hα hab)
  have hC : IsQuasiGRS α v k ℓ (P.map (grsFullEvalLinearMap α v)) :=
    (isQuasiGRS_map_grsFullEvalLinearMap_iff hα v hk hPdeg).mpr hP
  obtain ⟨ℓ', hℓ'le, hC_I⟩ := prop_shorten_qGRS hα hk hC hI hdim
  let P_I : Submodule F F[X] := P.comap (LinearMap.mulLeft F (vanishingPoly α I))
  have hsh_eq : shorten (P.map (grsFullEvalLinearMap α v)) s =
      P_I.map (grsFullEvalLinearMap α' v') := by
    ext y
    rw [mem_shorten_map_grsFullEvalLinearMap_iff hα v I P y, Submodule.mem_map]
    rfl
  have hcard_s : Fintype.card s = Fintype.card ι - I.card := card_compl_finset I
  have hk' : k - I.card ≤ Fintype.card s := by omega
  have hk'1 : 1 ≤ k - I.card := by omega
  have hP_Ideg : P_I ≤ Polynomial.degreeLT F (Fintype.card s) := by
    intro g hg
    rw [hcard_s, ← vanishingPoly_mul_mem_degreeLT_iff α I (Fintype.card ι) g]
    exact hPdeg hg
  have hfinP : FiniteDimensional F P := hP.finiteDimensional
  have hP_Imax : P_I ≤ Polynomial.degreeLT F (polyMaxDeg P - I.card + 1) := by
    intro g hg
    have hmul : vanishingPoly α I * g ∈ Polynomial.degreeLT F (polyMaxDeg P + 1) :=
      le_degreeLT_polyMaxDeg_add_one P hg
    rw [vanishingPoly_mul_mem_degreeLT_iff] at hmul
    have hsub : polyMaxDeg P + 1 - I.card = polyMaxDeg P - I.card + 1 := by omega
    rwa [hsub] at hmul
  have hd'_le : polyMaxDeg P_I ≤ polyMaxDeg P - I.card := by
    have hle := polyMaxDeg_le_of_le_degreeLT hP_Imax
    omega
  rw [hsh_eq] at hC_I ⊢
  have hsq := prop_dim_sq_qGRS hα' v' hk'1 hk' hP_Ideg hC_I
  have hb1 : (ℓ' + 2) * (k - I.card) - 1 - ℓ' * (ℓ' - 1) / 2 ≤
      (ℓ + 2) * (k - I.card) - 1 - ℓ * (ℓ - 1) / 2 :=
    bound1_mono_twist hk'1 hℓ'le (by omega)
  have hb2 : k - I.card + polyMaxDeg P_I + ℓ' * (ℓ' + 1) / 2 ≤
      k + polyMaxDeg P - 2 * I.card + ℓ * (ℓ + 1) / 2 := by
    have hmul_le : ℓ' * (ℓ' + 1) / 2 ≤ ℓ * (ℓ + 1) / 2 := by
      rw [← choose_two_succ_eq_div, ← choose_two_succ_eq_div]
      exact Nat.choose_le_choose 2 (Nat.add_le_add_right hℓ'le 1)
    omega
  have hb3 : 2 * polyMaxDeg P_I + 1 ≤ 2 * (polyMaxDeg P - I.card) + 1 := by omega
  exact hsq.trans (min_le_min hb1 (min_le_min hb2 hb3))

/-- **Corollary `cor:sq_TGRS` (repaired)**: for a TGRS code `C = tgrsCode α v h t η` of
dimension `k ≥ 1` with `Fintype.card κ ≤ k ≤ Fintype.card ι`, `1 ≤ t r ≤ Fintype.card ι - k`,
`t_max := Finset.univ.sup t`, and any `I : Finset ι` satisfying `I.card ≤ k - Fintype.card κ`,
`I.card < k`, and `Module.finrank F (shorten C {x | x ∉ I}) = k - I.card`, `dim (C_I²)` satisfies
all three TGRS Schur-square bounds. -/
theorem cor_sq_TGRS_repaired {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) (hℓk : Fintype.card κ ≤ k) (h : κ → Fin k) {t : κ → ℕ}
    (ht : ∀ r, 1 ≤ t r ∧ t r ≤ Fintype.card ι - k) (η : κ → F) {I : Finset ι}
    (hI : I.card ≤ k - Fintype.card κ) (hIk : I.card < k)
    (hdim : Module.finrank F (shorten (tgrsCode α v h t η) {x | x ∉ I}) = k - I.card) :
    Module.finrank F (schurSquare (shorten (tgrsCode α v h t η) {x | x ∉ I})) ≤
      min ((Fintype.card κ + 2) * (k - I.card) - 1 - Fintype.card κ * (Fintype.card κ - 1) / 2)
        (min (2 * k + Finset.univ.sup t - 1 - 2 * I.card +
            Fintype.card κ * (Fintype.card κ + 1) / 2)
          (2 * (k + Finset.univ.sup t - I.card) - 1)) := by
  let ℓ := Fintype.card κ
  let t_max := Finset.univ.sup t
  let P := tgrsPolySubspace h t η
  obtain ⟨ℓ', hℓ'le, hP⟩ := exists_isPolyQuasiGRS_tgrsPolySubspace (fun r ↦ (ht r).1) η
  have hPdeg : P ≤ Polynomial.degreeLT F (Fintype.card ι) :=
    tgrsPolySubspace_le_degreeLT_card hk (fun r ↦ (ht r).1) (fun r ↦ (ht r).2) η
  have hPmax : P ≤ Polynomial.degreeLT F (k + t_max) :=
    tgrsPolySubspace_le_degreeLT (fun r ↦ (ht r).1)
      (fun r ↦ Finset.le_sup (Finset.mem_univ r)) η
  have hd_le : polyMaxDeg P ≤ k + t_max - 1 := polyMaxDeg_le_of_le_degreeLT hPmax
  have hI' : I.card ≤ k - ℓ' := hI.trans (Nat.sub_le_sub_left hℓ'le k)
  rw [tgrsCode_def] at hdim ⊢
  obtain ⟨hI_d, hsq⟩ := thm_dimCI2_repaired hα v hPdeg hP hI' hIk hdim
  have hk'1 : 1 ≤ k - I.card := by omega
  have hℓk' : ℓ ≤ k - I.card := by omega
  have hb1 : (ℓ' + 2) * (k - I.card) - 1 - ℓ' * (ℓ' - 1) / 2 ≤
      (ℓ + 2) * (k - I.card) - 1 - ℓ * (ℓ - 1) / 2 :=
    bound1_mono_twist hk'1 hℓ'le hℓk'
  have hb2 : k + polyMaxDeg P - 2 * I.card + ℓ' * (ℓ' + 1) / 2 ≤
      2 * k + t_max - 1 - 2 * I.card + ℓ * (ℓ + 1) / 2 := by
    have hmul_le : ℓ' * (ℓ' + 1) / 2 ≤ ℓ * (ℓ + 1) / 2 := by
      rw [← choose_two_succ_eq_div, ← choose_two_succ_eq_div]
      exact Nat.choose_le_choose 2 (Nat.add_le_add_right hℓ'le 1)
    omega
  have hb3 : 2 * (polyMaxDeg P - I.card) + 1 ≤ 2 * (k + t_max - I.card) - 1 := by omega
  exact hsq.trans (min_le_min hb1 (min_le_min hb2 hb3))

end QuasiGRSSchurBounds


end Papers.arxiv_2412_15160
