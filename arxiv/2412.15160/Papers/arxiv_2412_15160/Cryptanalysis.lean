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

public import Papers.arxiv_2412_15160.QuasiGRS
public import Papers.arxiv_2412_15160.PolynomialSubspaces
public import Papers.arxiv_2412_15160.PolynomialCounting

/-!
# Cryptanalysis of Single-Twist TGRS McEliece Variants: Step 1 Code Transfer

This module formalizes Sections 2.2–2.4, Lemma 3, and Sections 5.1–5.2.1
(Step 1) of Couvreur, Pratihar, Tanısalı, and Zappatore, "On the structure of the Schur squares of
Twisted Generalized Reed-Solomon codes and application to cryptanalysis" (`arXiv:2412.15160`, v2),
under standard Lean axioms:

1. **Evaluation and shortening bridges (Sections 2.2–2.4, Lemma 3 & Section 5.1)**: GRS
   Schur-product and shortening formulas, polynomial product dimension bounds, the exact
   identification of shortened evaluation codes with `shortenedPolySubspace (vanishingPoly α I) P`,
   zero-padded ambient images, Lemma 3 (`lem_codim1_shortened`), and the Section 5.1 codimension
   diagrams (`One_file.tex:L1050-1069`, `codim = 1` or `0`).
2. **Step 1 — Code-level distinguisher probability transfer (Section 5.2.1)**:
   injectivity of `grsFullEvalLinearMap α (v * v)` on `mulSubspace (span {f₁, f₂, f₃}) P` for
   `f₁, f₂, f₃ ∈ M` and on `mulSubspace (span {f₁, f₂, f₃}) E` for `f₁, f₂, f₃ ∈ P` under
   `2 * k - 2 + t < Fintype.card ι`, yielding faithful code-level probability transfer for Case 1
   (`step1_case1_code_transfer`) and Case 2 (`step1_case2_shorten_transfer`, under
   `2 * k - 2 + t - Fintype.card ι < I.card`). -/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open TauCeti CodingTheory Polynomial

/-! ### Sections 2.2–2.4 & 5.1: Evaluation, product, and shortening bridges -/

section EvaluationAndShorteningBridges

/-- **Proposition (`prop:sq_GRS`)**: the Schur product of two GRS codes with common evaluation
map `α` is the GRS code of dimension `k + l - 1` and multiplied column multipliers `v * w`. -/
theorem prop_sq_GRS {F ι : Type*} [Field F] (α : ι → F) (v w : ι → Fˣ) {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) :
    schurCode (grsCode α v k) (grsCode α w l) = grsCode α (v * w) (k + l - 1) :=
  grsCode_schurCode_grsCode α v w hk hl

/-- **Lemma (`lem_shorten_grs`)**: shortening an `[n, k]` GRS code at `I` gives an
`[n - |I|, k - |I|]` GRS code. -/
theorem lem_shorten_grs {F ι : Type*} [Field F] [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (v : ι → Fˣ) (I : Finset ι) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    shorten (grsCode α v k) {x | x ∉ I} =
      grsCode (fun j ↦ α j.1) (shortenGRSMultiplier hα v I) (k - I.card) ∧
    Module.finrank F (shorten (grsCode α v k) {x | x ∉ I}) = k - I.card :=
  ⟨shorten_grsCode hα v I k, finrank_shorten_grsCode hα v I hk⟩

/-- **Proposition (`prop:dim_prod_space_poly`)**: upper bounds on the dimension of polynomial
product and square subspaces. -/
theorem prop_dim_prod_space_poly {F : Type*} [Field F] (P R : Submodule F F[X])
    [FiniteDimensional F P] [FiniteDimensional F R] :
    Module.finrank F (Polynomial.mulSubspace P R) ≤
        Module.finrank F P * Module.finrank F R ∧
      Module.finrank F (Polynomial.squareSubspace P) ≤
        (Module.finrank F P + 1).choose 2 :=
  ⟨Polynomial.finrank_mulSubspace_le P R, Polynomial.finrank_squareSubspace_le P⟩

/-- **Proposition (`prop:prod_space_poly_bounded`)**: product of bounded-degree polynomial
subspaces. -/
theorem prop_prod_space_poly_bounded (F : Type*) [Field F] {k l : ℕ} (hk : 1 ≤ k)
    (hl : 1 ≤ l) :
    Polynomial.mulSubspace (Polynomial.degreeLT F k) (Polynomial.degreeLT F l) =
      Polynomial.degreeLT F (k + l - 1) :=
  Polynomial.mulSubspace_degreeLT hk hl

/-- **Proposition (`prop:bounding_dim_prod`)**: the dimension of the Schur square of an
evaluation code `P.map (grsFullEvalLinearMap α v)` is bounded by
`finrank F (squareSubspace P)`. -/
theorem prop_bounding_dim_prod {F ι : Type*} [Field F] (α : ι → F) (v : ι → Fˣ)
    (P : Submodule F F[X]) [FiniteDimensional F (Polynomial.squareSubspace P)] :
    Module.finrank F (schurSquare (P.map (grsFullEvalLinearMap α v))) ≤
      Module.finrank F (Polynomial.squareSubspace P) := by
  have : FiniteDimensional F (Polynomial.mulSubspace P P) := by
    rwa [← Polynomial.squareSubspace_def]
  rw [schurSquare_def, Polynomial.squareSubspace_def]
  exact finrank_schurCode_map_grsFullEvalLinearMap_le α v v P P

/-- **Shortening polynomial isomorphism (`sss:shorten_poly`)**: for injective `α` and deleted
coordinate set `I`, shortening `P.map (grsFullEvalLinearMap α v)` at `I` equals the
`shortenGRSMultiplier`-weighted evaluation of `P.comap (LinearMap.mulLeft F (vanishingPoly α I))`.
-/
theorem shorten_eval_eq_map_shortenedPolySubspace {F ι : Type*} [Field F] {α : ι → F}
    (hα : Function.Injective α) (v : ι → Fˣ) (I : Finset ι) (P : Submodule F F[X]) :
    shorten (P.map (grsFullEvalLinearMap α v)) {x | x ∉ I} =
      (P.comap (LinearMap.mulLeft F (vanishingPoly α I))).map
        (grsFullEvalLinearMap (fun j ↦ α j.1) (shortenGRSMultiplier hα v I)) := by
  ext y
  rw [mem_shorten_map_grsFullEvalLinearMap_iff hα, Submodule.mem_map]
  rfl

/-- **Zero-padded ambient shortening image**: for injective `α`, evaluating
`shortenedPolySubspace (vanishingPoly α I) P` under `grsFullEvalLinearMap α v` equals the
subcode of `P.map (grsFullEvalLinearMap α v)` consisting of codewords vanishing on `I`. -/
theorem map_shortenedPolySubspace_eq_inf_pi {F ι : Type*} [Field F] {α : ι → F}
    (hα : Function.Injective α) (v : ι → Fˣ) (I : Finset ι) (P : Submodule F F[X]) :
    (shortenedPolySubspace (vanishingPoly α I) P).map (grsFullEvalLinearMap α v) =
      (P.map (grsFullEvalLinearMap α v)) ⊓
        Submodule.pi (I : Set ι) fun _ ↦ (⊥ : Submodule F F) := by
  ext y
  rw [Submodule.mem_inf, Submodule.mem_pi, Submodule.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [mem_shortenedPolySubspace] at hf
    refine ⟨Submodule.mem_map_of_mem hf.1, fun i hi ↦ ?_⟩
    rw [Submodule.mem_bot, grsFullEvalLinearMap_apply]
    obtain ⟨g, rfl⟩ := hf.2
    rw [Polynomial.eval_mul, (eval_vanishingPoly_eq_zero_iff hα I i).mpr hi, zero_mul, mul_zero]
  · rintro ⟨hyP, hy0⟩
    obtain ⟨f, hfP, rfl⟩ := Submodule.mem_map.mp hyP
    have hvan : vanishingPoly α I ∣ f := by
      rw [vanishingPoly_dvd_iff_forall_eval_eq_zero hα I f]
      intro i hi
      have h0 := (Submodule.mem_bot F).mp (hy0 i hi)
      rw [grsFullEvalLinearMap_apply, Units.mul_right_eq_zero] at h0
      exact h0
    exact ⟨f, mem_shortenedPolySubspace.mpr ⟨hfP, hvan⟩, rfl⟩

/-- `shortenedPolySubspace (vanishingPoly α I) (Polynomial.degreeLT F k)` equals the image of
`Polynomial.degreeLT F (k - I.card)` under multiplication by `vanishingPoly α I`. -/
theorem shortenedPolySubspace_degreeLT_eq_map {F ι : Type*} [Field F] (α : ι → F)
    (I : Finset ι) (k : ℕ) :
    shortenedPolySubspace (vanishingPoly α I) (Polynomial.degreeLT F k) =
      (Polynomial.degreeLT F (k - I.card)).map (LinearMap.mulLeft F (vanishingPoly α I)) := by
  ext f
  rw [mem_shortenedPolySubspace, Submodule.mem_map]
  constructor
  · rintro ⟨hf, g, rfl⟩
    exact ⟨g, (vanishingPoly_mul_mem_degreeLT_iff α I k g).mp hf, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨(vanishingPoly_mul_mem_degreeLT_iff α I k g).mpr hg, g, rfl⟩

private theorem finrank_map_mulLeft {F : Type*} [Field F] {p : F[X]} (hp : p ≠ 0)
    (Q : Submodule F F[X]) :
    Module.finrank F (Q.map (LinearMap.mulLeft F p)) = Module.finrank F Q := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj fun _ _ hab ↦ Subtype.ext (mul_left_cancel₀ hp hab)

private theorem map_comap_mulLeft {F : Type*} [Field F] (p : F[X]) (Q : Submodule F F[X]) :
    (Q.comap (LinearMap.mulLeft F p)).map (LinearMap.mulLeft F p) =
      Q ⊓ LinearMap.range (LinearMap.mulLeft F p) := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_comap, LinearMap.mulLeft_apply, Submodule.mem_inf,
    LinearMap.mem_range]
  exact ⟨fun ⟨g, hg, hgx⟩ ↦ ⟨hgx ▸ hg, g, hgx⟩, fun ⟨hxQ, g, hgx⟩ ↦ ⟨g, hgx.symm ▸ hxQ, hgx⟩⟩

private theorem shortenedPolySubspace_eq_map_comap' {F : Type*} [Field F] (p : F[X])
    (Q : Submodule F F[X]) :
    shortenedPolySubspace p Q =
      (Q.comap (LinearMap.mulLeft F p)).map (LinearMap.mulLeft F p) := by
  rw [map_comap_mulLeft, shortenedPolySubspace_def]

private theorem finrank_comap_mulLeft_codim_le_one {F : Type*} [Field F] {k : ℕ}
    {A B : Submodule F F[X]} (hAB : A ≤ B) (hB : B ≤ Polynomial.degreeLT F k)
    (hcodim : Module.finrank F A + 1 = Module.finrank F B) {p : F[X]} (hp : p ≠ 0) :
    A.comap (LinearMap.mulLeft F p) ≤ B.comap (LinearMap.mulLeft F p) ∧
      (Module.finrank F (A.comap (LinearMap.mulLeft F p)) =
          Module.finrank F (B.comap (LinearMap.mulLeft F p)) ∨
        Module.finrank F (A.comap (LinearMap.mulLeft F p)) + 1 =
          Module.finrank F (B.comap (LinearMap.mulLeft F p))) := by
  have hfinB : FiniteDimensional F B :=
    Module.Finite.of_injective (Submodule.inclusion hB) (Submodule.inclusion_injective hB)
  have hfinA : FiniteDimensional F A := Submodule.finiteDimensional_of_le hAB
  let Rp := LinearMap.range (LinearMap.mulLeft F p)
  have hfinA' : FiniteDimensional F (A ⊓ Rp : Submodule F F[X]) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hfinB' : FiniteDimensional F (B ⊓ Rp : Submodule F F[X]) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hdimA : Module.finrank F (A.comap (LinearMap.mulLeft F p)) =
      Module.finrank F (A ⊓ Rp : Submodule F F[X]) := by
    rw [← finrank_map_mulLeft hp, map_comap_mulLeft]
  have hdimB : Module.finrank F (B.comap (LinearMap.mulLeft F p)) =
      Module.finrank F (B ⊓ Rp : Submodule F F[X]) := by
    rw [← finrank_map_mulLeft hp, map_comap_mulLeft]
  have hle_dim : Module.finrank F (A ⊓ Rp : Submodule F F[X]) ≤
      Module.finrank F (B ⊓ Rp : Submodule F F[X]) :=
    Submodule.finrank_mono (inf_le_inf_right Rp hAB)
  have hinf : A ⊓ (B ⊓ Rp) = A ⊓ Rp := by rw [← inf_assoc, inf_eq_left.mpr hAB]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A (B ⊓ Rp)
  have hsup_dim : Module.finrank F (A ⊔ (B ⊓ Rp) : Submodule F F[X]) ≤ Module.finrank F B :=
    Submodule.finrank_mono (sup_le hAB inf_le_left)
  rw [hinf] at hgrass
  rw [hdimA, hdimB]
  exact ⟨Submodule.comap_mono hAB, by omega⟩

/-- **Lemma 3 (`\label{codim1 lemma}`, `One_file.tex:L705-710`)**: for any codimension-`1`
subspace `E ≤ Polynomial.degreeLT F k` and vanishing polynomial `p = vanishingPoly α I`,
the shortened polynomial subspace `E_p = shortenedPolySubspace p E` is contained in
`p · F[X]_{< k - |I|}` with codimension `0` or `1`. -/
theorem lem_codim1_shortened {F ι : Type*} [Field F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hcodim : Module.finrank F E + 1 = Module.finrank F (Polynomial.degreeLT F k))
    (α : ι → F) (I : Finset ι) :
    let p := vanishingPoly α I
    let Ep := shortenedPolySubspace p E
    let Gp := (Polynomial.degreeLT F (k - I.card)).map (LinearMap.mulLeft F p)
    Ep ≤ Gp ∧
      (Module.finrank F Ep = Module.finrank F Gp ∨
        Module.finrank F Ep + 1 = Module.finrank F Gp) ∧
      Module.finrank F Gp = k - I.card := by
  intro p Ep Gp
  have hp0 : p ≠ 0 := vanishingPoly_ne_zero α I
  have hEG := finrank_comap_mulLeft_codim_le_one hE le_rfl hcodim hp0
  have hcomap_G : (Polynomial.degreeLT F k).comap (LinearMap.mulLeft F p) =
      Polynomial.degreeLT F (k - I.card) := by
    ext g; exact vanishingPoly_mul_mem_degreeLT_iff α I k g
  have hEp_eq : Ep = (E.comap (LinearMap.mulLeft F p)).map (LinearMap.mulLeft F p) :=
    shortenedPolySubspace_eq_map_comap' p E
  have hGp_eq : Gp = ((Polynomial.degreeLT F k).comap (LinearMap.mulLeft F p)).map
      (LinearMap.mulLeft F p) := by rw [hcomap_G]
  have hEp_dim : Module.finrank F Ep = Module.finrank F (E.comap (LinearMap.mulLeft F p)) := by
    rw [hEp_eq, finrank_map_mulLeft hp0]
  have hGp_dim : Module.finrank F Gp = k - I.card := by
    rw [finrank_map_mulLeft hp0, Polynomial.finrank_degreeLT]
  have hGp_dim' : Module.finrank F Gp =
      Module.finrank F ((Polynomial.degreeLT F k).comap (LinearMap.mulLeft F p)) := by
    rw [hGp_eq, finrank_map_mulLeft hp0]
  exact ⟨by rw [hEp_eq, hGp_eq]; exact Submodule.map_mono hEG.1,
    by rw [hEp_dim, hGp_dim']; exact hEG.2, hGp_dim⟩

/-- **Section 5.1 unshortened codimension diagram (`One_file.tex:L1050-1069`)**: for `1 ≤ t` and
`h : Fin k` (so `1 ≤ k`), `M = Polynomial.monomialOmit F k {(h : ℕ)}` has codimension `1` in both
`Polynomial.degreeLT F k` and `P = tgrsPolySubspace ![h] ![t] ![η]`. -/
theorem sec51_unshortened_diagram (F : Type*) [Field F] {k t : ℕ} (ht : 1 ≤ t)
    (h : Fin k) (η : F) :
    let M := Polynomial.monomialOmit F k {(h : ℕ)}
    let P := tgrsPolySubspace (![h] : Fin 1 → Fin k) ![t] ![η]
    M ≤ Polynomial.degreeLT F k ∧
      Module.finrank F M + 1 = Module.finrank F (Polynomial.degreeLT F k) ∧
    M ≤ P ∧ Module.finrank F M + 1 = Module.finrank F P := by
  intro M P
  have hM_dim : Module.finrank F M = k - 1 := Polynomial.finrank_monomialOmit_singleton h.isLt
  have hdeg_dim : Module.finrank F (Polynomial.degreeLT F k) = k := Polynomial.finrank_degreeLT k
  have hP_dim : Module.finrank F P = k :=
    finrank_tgrsPolySubspace (fun r ↦ by fin_cases r; exact ht) ![η]
  have hMP : M ≤ P := by
    dsimp only [M, P]; rw [tgrsPolySubspace_singleton_eq_monomialOmit_sup]; exact le_sup_left
  exact ⟨Polynomial.monomialOmit_le_degreeLT k {(h : ℕ)},
    by have := h.isLt; omega, hMP, by have := h.isLt; omega⟩

/-- **Section 5.1 shortened codimension diagram (`One_file.tex:L1050-1069`)**: for `1 ≤ t`,
`h : Fin k` (so `1 ≤ k`), `η : F`, and `I : Finset ι`, `M_{p_I}` has codimension `0` or `1` inside
both `p_I * F[X]_{< k - |I|}` and `P_{p_I}`, and strictly codimension `1` inside `P_{p_I}` whenever
`finrank F M_{p_I} + 1 = k - I.card` and `finrank F P_{p_I} = k - I.card`. -/
theorem sec51_shortened_diagram {F ι : Type*} [Field F] {k t : ℕ} (ht : 1 ≤ t)
    (h : Fin k) (η : F) (α : ι → F) (I : Finset ι) :
    let p := vanishingPoly α I
    let M := Polynomial.monomialOmit F k {(h : ℕ)}
    let P := tgrsPolySubspace (![h] : Fin 1 → Fin k) ![t] ![η]
    let Mp := shortenedPolySubspace p M
    let Gp := (Polynomial.degreeLT F (k - I.card)).map (LinearMap.mulLeft F p)
    let Pp := shortenedPolySubspace p P
    Mp ≤ Gp ∧ (Module.finrank F Mp = Module.finrank F Gp ∨
        Module.finrank F Mp + 1 = Module.finrank F Gp) ∧
      Module.finrank F Gp = k - I.card ∧
      Mp ≤ Pp ∧ (Module.finrank F Mp = Module.finrank F Pp ∨
        Module.finrank F Mp + 1 = Module.finrank F Pp) ∧
      (Module.finrank F Mp + 1 = k - I.card → Module.finrank F Pp = k - I.card →
        Module.finrank F Mp + 1 = Module.finrank F Pp) := by
  intro p M P Mp Gp Pp
  have hp0 : p ≠ 0 := vanishingPoly_ne_zero α I
  have hdiag := sec51_unshortened_diagram F ht h η
  have hMG := finrank_comap_mulLeft_codim_le_one hdiag.1 le_rfl hdiag.2.1 hp0
  have hP_deg : P ≤ Polynomial.degreeLT F (k + t) :=
    tgrsPolySubspace_le_degreeLT (fun r ↦ by fin_cases r; exact ht)
      (fun r ↦ by fin_cases r; exact le_rfl) ![η]
  have hMP := finrank_comap_mulLeft_codim_le_one hdiag.2.2.1 hP_deg hdiag.2.2.2 hp0
  have hcomap_G : (Polynomial.degreeLT F k).comap (LinearMap.mulLeft F p) =
      Polynomial.degreeLT F (k - I.card) := by
    ext g; exact vanishingPoly_mul_mem_degreeLT_iff α I k g
  have hMp_eq : Mp = (M.comap (LinearMap.mulLeft F p)).map (LinearMap.mulLeft F p) :=
    shortenedPolySubspace_eq_map_comap' p M
  have hPp_eq : Pp = (P.comap (LinearMap.mulLeft F p)).map (LinearMap.mulLeft F p) :=
    shortenedPolySubspace_eq_map_comap' p P
  have hGp_eq : Gp = ((Polynomial.degreeLT F k).comap (LinearMap.mulLeft F p)).map
      (LinearMap.mulLeft F p) := by rw [hcomap_G]
  have hMp_dim : Module.finrank F Mp = Module.finrank F (M.comap (LinearMap.mulLeft F p)) := by
    rw [hMp_eq, finrank_map_mulLeft hp0]
  have hPp_dim : Module.finrank F Pp = Module.finrank F (P.comap (LinearMap.mulLeft F p)) := by
    rw [hPp_eq, finrank_map_mulLeft hp0]
  have hGp_dim : Module.finrank F Gp = k - I.card := by
    rw [finrank_map_mulLeft hp0, Polynomial.finrank_degreeLT]
  have hGp_dim' : Module.finrank F Gp =
      Module.finrank F ((Polynomial.degreeLT F k).comap (LinearMap.mulLeft F p)) := by
    rw [hGp_eq, finrank_map_mulLeft hp0]
  exact ⟨by rw [hMp_eq, hGp_eq]; exact Submodule.map_mono hMG.1,
    by rw [hMp_dim, hGp_dim']; exact hMG.2, hGp_dim,
    by rw [hMp_eq, hPp_eq]; exact Submodule.map_mono hMP.1,
    by rw [hMp_dim, hPp_dim]; exact hMP.2,
    fun hcodimG hcodimC ↦ by omega⟩

end EvaluationAndShorteningBridges

/-! ### Section 5.2.1 Step 1: Code-level distinguisher transfer and shortening recovery -/

section Step1CodeTransfer

/-- Finite set of codewords of a linear code `C : LinearCode F ι` over a finite field `F`. -/
def codeFinset (F ι : Type*) [Field F] [Fintype F] [Fintype ι] (C : LinearCode F ι) :
    Finset (ι → F) :=
  @Finset.filter _ (· ∈ C) (Classical.decPred _)
    (@Finset.univ _ (@Pi.instFintype ι (fun _ ↦ F) (Classical.decEq ι) _ _))

/-- Defining filter characterization of `codeFinset`. -/
theorem codeFinset_def (F ι : Type*) [Field F] [Fintype F] [Fintype ι] (C : LinearCode F ι) :
    codeFinset F ι C = @Finset.filter _ (· ∈ C) (Classical.decPred _)
      (@Finset.univ _ (@Pi.instFintype ι (fun _ ↦ F) (Classical.decEq ι) _ _)) := (rfl)

/-- Membership in `codeFinset F ι C` coincides with membership in `C`. -/
@[simp]
theorem mem_codeFinset {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {C : LinearCode F ι}
    {x : ι → F} : x ∈ codeFinset F ι C ↔ x ∈ C := by
  rw [codeFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp [@Finset.mem_univ _ (@Pi.instFintype ι (fun _ ↦ F) (Classical.decEq ι) _ _)]

/-- Finite set `C³` of triples of codewords in `C`. -/
def codeTripleSet (F ι : Type*) [Field F] [Fintype F] [Fintype ι] (C : LinearCode F ι) :
    Finset ((ι → F) × (ι → F) × (ι → F)) :=
  codeFinset F ι C ×ˢ (codeFinset F ι C ×ˢ codeFinset F ι C)

/-- Defining product characterization of `codeTripleSet`. -/
theorem codeTripleSet_def (F ι : Type*) [Field F] [Fintype F] [Fintype ι] (C : LinearCode F ι) :
    codeTripleSet F ι C = codeFinset F ι C ×ˢ (codeFinset F ι C ×ˢ codeFinset F ι C) := (rfl)

/-- Membership in `codeTripleSet F ι C` holds iff all three components lie in `C`. -/
@[simp]
theorem mem_codeTripleSet {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {C : LinearCode F ι}
    {x : (ι → F) × (ι → F) × (ι → F)} :
    x ∈ codeTripleSet F ι C ↔ x.1 ∈ C ∧ x.2.1 ∈ C ∧ x.2.2 ∈ C := by
  simp only [codeTripleSet_def, Finset.mem_product, mem_codeFinset]

/-- Code-level accepted initial triples in Algorithm 1: triples `(x₁, x₂, x₃) ∈ C³` such that
`finrank F (schurCode (span {x₁, x₂, x₃}) C) ≤ 2 * k + 2`. -/
def codeAcceptedInitialSet (F ι : Type*) [Field F] [Fintype F] [Fintype ι] (k : ℕ)
    (C : LinearCode F ι) : Finset ((ι → F) × (ι → F) × (ι → F)) :=
  @Finset.filter _ (fun x : (ι → F) × (ι → F) × (ι → F) ↦
      Module.finrank F (schurCode (Submodule.span F {x.1, x.2.1, x.2.2}) C) ≤ 2 * k + 2)
    (Classical.decPred _) (codeTripleSet F ι C)

/-- Defining filter characterization of `codeAcceptedInitialSet`. -/
theorem codeAcceptedInitialSet_def (F ι : Type*) [Field F] [Fintype F] [Fintype ι] (k : ℕ)
    (C : LinearCode F ι) :
    codeAcceptedInitialSet F ι k C =
      @Finset.filter _ (fun x : (ι → F) × (ι → F) × (ι → F) ↦
          Module.finrank F (schurCode (Submodule.span F {x.1, x.2.1, x.2.2}) C) ≤ 2 * k + 2)
        (Classical.decPred _) (codeTripleSet F ι C) := (rfl)

/-- Membership characterization for `codeAcceptedInitialSet`. -/
@[simp]
theorem mem_codeAcceptedInitialSet {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {k : ℕ}
    {C : LinearCode F ι} {x : (ι → F) × (ι → F) × (ι → F)} :
    x ∈ codeAcceptedInitialSet F ι k C ↔
      x.1 ∈ C ∧ x.2.1 ∈ C ∧ x.2.2 ∈ C ∧
        Module.finrank F (schurCode (Submodule.span F {x.1, x.2.1, x.2.2}) C) ≤ 2 * k + 2 := by
  rw [codeAcceptedInitialSet_def, @Finset.mem_filter _ _ (Classical.decPred _), mem_codeTripleSet]
  tauto

/-- Code-level accepted append triples in Algorithm 1: triples in `codeAcceptedInitialSet` whose
first two coordinates lie in the target subcode `C₀`. -/
def codeAcceptedAppendSet (F ι : Type*) [Field F] [Fintype F] [Fintype ι] (k : ℕ)
    (C₀ C : LinearCode F ι) : Finset ((ι → F) × (ι → F) × (ι → F)) :=
  @Finset.filter _ (fun x : (ι → F) × (ι → F) × (ι → F) ↦ x.1 ∈ C₀ ∧ x.2.1 ∈ C₀)
    (Classical.decPred _) (codeAcceptedInitialSet F ι k C)

/-- Defining filter characterization of `codeAcceptedAppendSet`. -/
theorem codeAcceptedAppendSet_def (F ι : Type*) [Field F] [Fintype F] [Fintype ι] (k : ℕ)
    (C₀ C : LinearCode F ι) :
    codeAcceptedAppendSet F ι k C₀ C =
      @Finset.filter _ (fun x : (ι → F) × (ι → F) × (ι → F) ↦ x.1 ∈ C₀ ∧ x.2.1 ∈ C₀)
        (Classical.decPred _) (codeAcceptedInitialSet F ι k C) := (rfl)

/-- Membership characterization for `codeAcceptedAppendSet`. -/
@[simp]
theorem mem_codeAcceptedAppendSet {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {k : ℕ}
    {C₀ C : LinearCode F ι} {x : (ι → F) × (ι → F) × (ι → F)} :
    x ∈ codeAcceptedAppendSet F ι k C₀ C ↔
      x ∈ codeAcceptedInitialSet F ι k C ∧ x.1 ∈ C₀ ∧ x.2.1 ∈ C₀ := by
  rw [codeAcceptedAppendSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]

private theorem span_triple_map {F E₁ E₂ : Type*} [Field F] [AddCommGroup E₁] [Module F E₁]
    [AddCommGroup E₂] [Module F E₂] (φ : E₁ →ₗ[F] E₂) (f₁ f₂ f₃ : E₁) :
    (Submodule.span F ({f₁, f₂, f₃} : Set E₁)).map φ =
      Submodule.span F ({φ f₁, φ f₂, φ f₃} : Set E₂) := by
  rw [Submodule.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]

private theorem span_triple_le {F E₁ : Type*} [Field F] [AddCommGroup E₁] [Module F E₁]
    {S : Submodule F E₁} {f₁ f₂ f₃ : E₁} (h₁ : f₁ ∈ S) (h₂ : f₂ ∈ S) (h₃ : f₃ ∈ S) :
    Submodule.span F ({f₁, f₂, f₃} : Set E₁) ≤ S :=
  Submodule.span_le.mpr fun _ hx ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

private theorem sup_span_le_degreeLT_add {F : Type*} [Field F] {k t : ℕ} (hk : 1 ≤ k)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) {c : F[X]}
    (hc0 : c ≠ 0) (hcdeg : c.natDegree = k - 1 + t) :
    E ⊔ Submodule.span F {c} ≤ Polynomial.degreeLT F (k + t) := by
  refine sup_le (hE.trans (Polynomial.degreeLT_mono (by omega))) ?_
  rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Polynomial.mem_degreeLT,
    Polynomial.degree_eq_natDegree hc0, hcdeg, Nat.cast_lt]
  omega

/-- **Step 1 evaluation injectivity on triple products**: when `1 ≤ k`,
`2 * k - 2 + t < Fintype.card ι`, `E ≤ Polynomial.degreeLT F k`, and `c ≠ 0` has degree
`k - 1 + t`, `grsFullEvalLinearMap α (v * v)` is injective on:
1. `mulSubspace (span {f₁, f₂, f₃}) (E ⊔ span {c})` for any `f₁, f₂, f₃ ∈ E` (preserving exact
   dimension `≤ 2 * k + 2`), and
2. `mulSubspace (span {f₁, f₂, f₃}) E` for ANY `f₁, f₂, f₃ ∈ E ⊔ span {c}`. -/
theorem step1_eval_injOn_mulSubspace {F ι : Type*} [Field F] [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (v : ι → Fˣ) {k t : ℕ} (hk : 1 ≤ k)
    (hdim_bound : 2 * k - 2 + t < Fintype.card ι) {E : Submodule F F[X]}
    (hE : E ≤ Polynomial.degreeLT F k) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) :
    (∀ f₁ f₂ f₃ : F[X], f₁ ∈ E → f₂ ∈ E → f₃ ∈ E →
      Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) (E ⊔ Submodule.span F {c}) ≤
        Polynomial.degreeLT F (Fintype.card ι) ∧
      Module.finrank F (schurCode
        (Submodule.span F {grsFullEvalLinearMap α v f₁, grsFullEvalLinearMap α v f₂,
          grsFullEvalLinearMap α v f₃})
        ((E ⊔ Submodule.span F {c}).map (grsFullEvalLinearMap α v))) =
        Module.finrank F
          (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) (E ⊔ Submodule.span F {c})) ∧
      Module.finrank F (schurCode
        (Submodule.span F {grsFullEvalLinearMap α v f₁, grsFullEvalLinearMap α v f₂,
          grsFullEvalLinearMap α v f₃})
        ((E ⊔ Submodule.span F {c}).map (grsFullEvalLinearMap α v))) ≤ 2 * k + 2) ∧
    (∀ f₁ f₂ f₃ : F[X],
      f₁ ∈ E ⊔ Submodule.span F {c} → f₂ ∈ E ⊔ Submodule.span F {c} →
      f₃ ∈ E ⊔ Submodule.span F {c} →
      Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) E ≤
        Polynomial.degreeLT F (Fintype.card ι) ∧
      Module.finrank F (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) E) ≤
        Module.finrank F (schurCode
          (Submodule.span F {grsFullEvalLinearMap α v f₁, grsFullEvalLinearMap α v f₂,
            grsFullEvalLinearMap α v f₃})
          ((E ⊔ Submodule.span F {c}).map (grsFullEvalLinearMap α v)))) := by
  let ev := grsFullEvalLinearMap α v
  let R := E ⊔ Submodule.span F {c}
  have hR_deg : R ≤ Polynomial.degreeLT F (k + t) :=
    sup_span_le_degreeLT_add hk hE hc0 hcdeg
  have hdeg_bound : 2 * k + t - 1 ≤ Fintype.card ι := by omega
  constructor
  · intro f₁ f₂ f₃ hf₁ hf₂ hf₃
    have hmul_le : Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) R ≤
        Polynomial.degreeLT F (Fintype.card ι) := by
      refine (Polynomial.mulSubspace_mono ((span_triple_le hf₁ hf₂ hf₃).trans hE) hR_deg).trans ?_
      rw [Polynomial.mulSubspace_degreeLT hk (by omega : 1 ≤ k + t)]
      exact Polynomial.degreeLT_mono (by omega)
    have hdim_eq : Module.finrank F
        (schurCode (Submodule.span F {ev f₁, ev f₂, ev f₃}) (R.map ev)) =
        Module.finrank F (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) R) := by
      rw [← span_triple_map]; exact finrank_schurCode_map_grsFullEvalLinearMap_eq hα v v hmul_le
    exact ⟨hmul_le, hdim_eq, hdim_eq ▸ subspace_mul_triple_finrank_le hE c hf₁ hf₂ hf₃⟩
  · intro f₁ f₂ f₃ hf₁ hf₂ hf₃
    have hmul_le : Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) E ≤
        Polynomial.degreeLT F (Fintype.card ι) := by
      refine (Polynomial.mulSubspace_mono ((span_triple_le hf₁ hf₂ hf₃).trans hR_deg) hE).trans ?_
      rw [Polynomial.mulSubspace_degreeLT (by omega : 1 ≤ k + t) hk]
      exact Polynomial.degreeLT_mono (by omega)
    have hdim_eq : Module.finrank F
        (schurCode (Submodule.span F {ev f₁, ev f₂, ev f₃}) (E.map ev)) =
        Module.finrank F (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) E) := by
      rw [← span_triple_map]; exact finrank_schurCode_map_grsFullEvalLinearMap_eq hα v v hmul_le
    have : FiniteDimensional F R := Module.Finite.of_injective
      (Submodule.inclusion hR_deg) (Submodule.inclusion_injective hR_deg)
    have : FiniteDimensional F (R.map ev) := Module.Finite.map _ _
    have : FiniteDimensional F (Submodule.span F ({ev f₁, ev f₂, ev f₃} : Set (ι → F))) :=
      FiniteDimensional.span_of_finite F (((Set.finite_singleton _).insert _).insert _)
    exact ⟨hmul_le, hdim_eq ▸
      Submodule.finrank_mono (schurCode_mono le_rfl (Submodule.map_mono le_sup_left))⟩

private def twistCoeff {F : Type*} [Field F] (k t : ℕ) (c f : F[X]) : F :=
  f.coeff (k - 1 + t) / c.coeff (k - 1 + t)

private def badTripleESet (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X])
    (c : F[X]) : Finset (F[X] × F[X] × F[X]) :=
  @Finset.filter _ (fun x : F[X] × F[X] × F[X] ↦
      ¬ (x.1 ∈ E ∧ x.2.1 ∈ E ∧ x.2.2 ∈ E) ∧
      Module.finrank F (Polynomial.mulSubspace (Submodule.span F {x.1, x.2.1, x.2.2}) E) ≤
        2 * k + 2)
    (Classical.decPred _)
    (spanJoinFinset F k E c ×ˢ (spanJoinFinset F k E c ×ˢ spanJoinFinset F k E c))

private lemma mem_badTripleESet {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {E : Submodule F F[X]} {c : F[X]} {x : F[X] × F[X] × F[X]} :
    x ∈ badTripleESet F k E c ↔
      x.1 ∈ spanJoinFinset F k E c ∧ x.2.1 ∈ spanJoinFinset F k E c ∧
        x.2.2 ∈ spanJoinFinset F k E c ∧ ¬ (x.1 ∈ E ∧ x.2.1 ∈ E ∧ x.2.2 ∈ E) ∧
        Module.finrank F (Polynomial.mulSubspace (Submodule.span F {x.1, x.2.1, x.2.2}) E) ≤
          2 * k + 2 := by
  rw [badTripleESet, @Finset.mem_filter _ _ (Classical.decPred _),
    Finset.mem_product, Finset.mem_product]
  tauto

private lemma coeff_twistCoeff_spec {F : Type*} [Field F] {k t : ℕ} (ht : 1 ≤ t)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) {f : F[X]} (hf : f ∈ E ⊔ Submodule.span F {c}) :
    f - twistCoeff k t c f • c ∈ E ∧ (twistCoeff k t c f = 0 ↔ f ∈ E) := by
  obtain ⟨e, he, s, hs, rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
  have hc_coeff0 : c.coeff (k - 1 + t) ≠ 0 := by
    rw [← hcdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hc0
  have hdegLT_coeff0 : ∀ p ∈ Polynomial.degreeLT F k, p.coeff (k - 1 + t) = 0 := by
    intro p hp
    rcases Nat.eq_zero_or_pos k with rfl | _
    · have hp0 : p = 0 := Polynomial.degree_eq_bot.mp (by
        cases hd : p.degree with
        | bot => rfl
        | coe d =>
          rw [Polynomial.mem_degreeLT, Nat.cast_zero, hd] at hp
          exact absurd hp (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
      rw [hp0, Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp hp).trans_le (Nat.cast_le.mpr (by omega)))
  have he0 : e.coeff (k - 1 + t) = 0 := hdegLT_coeff0 e (hE he)
  have ha_eq : twistCoeff k t c (e + a • c) = a := by
    simp only [twistCoeff, Polynomial.coeff_add, Polynomial.smul_eq_C_mul,
      Polynomial.coeff_C_mul, he0, zero_add, mul_div_cancel_right₀ _ hc_coeff0]
  rw [ha_eq]
  refine ⟨by simpa using he,
    ⟨fun ha0 ↦ by rw [ha0, zero_smul, add_zero]; exact he, fun hmem ↦ ?_⟩⟩
  have hcoeff := hdegLT_coeff0 (e + a • c) (hE hmem)
  rw [Polynomial.coeff_add, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, he0, zero_add,
    mul_eq_zero] at hcoeff
  exact hcoeff.resolve_right hc_coeff0

private def pivotMapE {F : Type*} [Field F] [DecidableEq F] (k t : ℕ) (c : F[X])
    (x : F[X] × F[X] × F[X]) : (F × F × F) × F[X] × F[X] × F[X] :=
  let a₁ := twistCoeff k t c x.1; let a₂ := twistCoeff k t c x.2.1
  let a₃ := twistCoeff k t c x.2.2
  if a₁ ≠ 0 then
    ((a₁, a₂, a₃), (x.1 - a₁ • c, x.2.1 - (a₂ / a₁) • x.1, x.2.2 - (a₃ / a₁) • x.1))
  else if a₂ ≠ 0 then ((a₁, a₂, a₃), (x.2.1 - a₂ • c, x.1, x.2.2 - (a₃ / a₂) • x.2.1))
  else ((a₁, a₂, a₃), (x.2.2 - a₃ • c, x.1, x.2.1))

private lemma pivotMapE_injOn {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k t : ℕ}
    {E : Submodule F F[X]} {c : F[X]} :
    Set.InjOn (pivotMapE k t c) (badTripleESet F k E c) := by
  rintro ⟨f₁, f₂, f₃⟩ _ ⟨g₁, g₂, g₃⟩ _ heq
  have hα : (twistCoeff k t c f₁, twistCoeff k t c f₂, twistCoeff k t c f₃) =
      (twistCoeff k t c g₁, twistCoeff k t c g₂, twistCoeff k t c g₃) := by
    have h1 := congrArg Prod.fst heq; dsimp only [pivotMapE] at h1; split_ifs at h1 <;> exact h1
  have hα₁ : twistCoeff k t c f₁ = twistCoeff k t c g₁ := congrArg Prod.fst hα
  have hα₂ : twistCoeff k t c f₂ = twistCoeff k t c g₂ := congrArg (fun p ↦ p.2.1) hα
  have hα₃ : twistCoeff k t c f₃ = twistCoeff k t c g₃ := congrArg (fun p ↦ p.2.2) hα
  have h2 := congrArg Prod.snd heq; dsimp only [pivotMapE] at h2
  by_cases ha₁ : twistCoeff k t c f₁ ≠ 0
  · have hb₁ : twistCoeff k t c g₁ ≠ 0 := hα₁ ▸ ha₁
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha₁ h,
      ite_eq_left_iff.mpr fun h ↦ absurd hb₁ h] at h2
    have hf₁g₁ : f₁ = g₁ := by
      have he1 := congrArg Prod.fst h2; dsimp only at he1
      rw [hα₁] at he1; exact sub_left_inj.mp he1
    have hd₂ := congrArg (fun p ↦ p.2.1) h2; have hd₃ := congrArg (fun p ↦ p.2.2) h2
    dsimp only at hd₂ hd₃; rw [hf₁g₁, hα₂] at hd₂; rw [hf₁g₁, hα₃] at hd₃
    exact Prod.ext hf₁g₁ (Prod.ext (sub_left_inj.mp hd₂) (sub_left_inj.mp hd₃))
  · have hb₁ : ¬ twistCoeff k t c g₁ ≠ 0 := hα₁ ▸ ha₁
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha₁,
      ite_eq_right_iff.mpr fun h ↦ absurd h hb₁] at h2
    by_cases ha₂ : twistCoeff k t c f₂ ≠ 0
    · have hb₂ : twistCoeff k t c g₂ ≠ 0 := hα₂ ▸ ha₂
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ha₂ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hb₂ h] at h2
      have hf₂g₂ : f₂ = g₂ := by
        have he2 := congrArg Prod.fst h2; dsimp only at he2
        rw [hα₂] at he2; exact sub_left_inj.mp he2
      have hd₃ := congrArg (fun p ↦ p.2.2) h2; dsimp only at hd₃; rw [hf₂g₂, hα₃] at hd₃
      exact Prod.ext (congrArg (fun p ↦ p.2.1) h2) (Prod.ext hf₂g₂ (sub_left_inj.mp hd₃))
    · have hb₂ : ¬ twistCoeff k t c g₂ ≠ 0 := hα₂ ▸ ha₂
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha₂,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb₂] at h2
      have hf₃g₃ : f₃ = g₃ := by
        have he3 := congrArg Prod.fst h2; dsimp only at he3
        rw [hα₃] at he3; exact sub_left_inj.mp he3
      exact Prod.ext (congrArg (fun p ↦ p.2.1) h2) (Prod.ext (congrArg (fun p ↦ p.2.2) h2) hf₃g₃)

private lemma span_triple_pivot_eq {F : Type*} [Field F] (a b : F) (f₁ f₂ f₃ : F[X]) :
    Submodule.span F ({f₁, f₂ - a • f₁, f₃ - b • f₁} : Set F[X]) =
      Submodule.span F ({f₁, f₂, f₃} : Set F[X]) := by
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> intro x hx <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  · rcases hx with h | h | h <;> rw [h]
    · exact Submodule.subset_span (by simp)
    · exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
    · exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
  · rcases hx with h | h | h <;> rw [h]
    · exact Submodule.subset_span (by simp)
    · rw [show f₂ = (f₂ - a • f₁) + a • f₁ by abel]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
    · rw [show f₃ = (f₃ - b • f₁) + b • f₁ by abel]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))

private lemma remark_reduction_E {F : Type*} [Field F] [DecidableEq F] {k t : ℕ} (ht : 1 ≤ t)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) {f₁ f₂ f₃ : F[X]}
    (hf₁R : f₁ ∈ E ⊔ Submodule.span F {c}) (hf₁E : f₁ ∉ E) (hf₂ : f₂ ∈ E) (hf₃ : f₃ ∈ E)
    (hgcd : SatisfiesGcdCond k t f₂ f₃) :
    2 * k + 2 < Module.finrank F (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) E) := by
  have hne := ne_zero_of_satisfiesGcdCond hgcd
  rw [satisfiesGcdCond_iff] at hgcd
  rcases hgcd with ⟨hf₂deg, hf₃deg, hlt⟩
  have hpair_eq := finrank_mul_span_pair_degreeLT_eq hf₂deg hf₃deg (Or.inl hne.1)
  have hsup_ge := finrank_mul_subspace_sup_ge hE hEdim f₂ f₃
  have htri_ge := finrank_triple_mul_E_ge ht hE hEdim hc0 hcdeg hf₁R hf₁E hf₂ hf₃
  have hk1 : 1 ≤ k := by
    by_contra hk0; have hk' : k = 0 := by omega
    subst hk'; rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf₂deg
    exact hne.1 (Polynomial.degree_eq_bot.mp (by
      cases hd : f₂.degree with
      | bot => rfl
      | coe d => rw [hd] at hf₂deg; exact absurd hf₂deg (not_lt.mpr (Nat.cast_nonneg d))))
  by_cases hkt : k < t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkt h] at hlt
    have h1 := htri_ge.1 hkt.le; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkt] at hlt
    rcases eq_or_lt_of_le (not_lt.mp hkt) with rfl | htk
    · have h1 := htri_ge.1 le_rfl; omega
    · have h1 := htri_ge.2 htk; omega

private lemma pivotMapE_mem_target {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k t : ℕ} (ht : 1 ≤ t) {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) {x : F[X] × F[X] × F[X]}
    (hx : x ∈ badTripleESet F k E c) :
    (pivotMapE k t c x).1 ≠ (0, 0, 0) ∧ (pivotMapE k t c x).2.1 ∈ subspaceFinset F k E ∧
      (pivotMapE k t c x).2.2 ∈
        (subspaceFinset F k E ×ˢ subspaceFinset F k E \ goodPairSubspaceSet F k t E) := by
  rcases x with ⟨f₁, f₂, f₃⟩; rw [mem_badTripleESet] at hx
  rcases hx with ⟨hf₁R, hf₂R, hf₃R, hnotE, hdim⟩
  rw [mem_spanJoinFinset hE] at hf₁R hf₂R hf₃R
  have hs₁ := coeff_twistCoeff_spec ht hE hc0 hcdeg hf₁R
  have hs₂ := coeff_twistCoeff_spec ht hE hc0 hcdeg hf₂R
  have hs₃ := coeff_twistCoeff_spec ht hE hc0 hcdeg hf₃R
  have hnot0 : (twistCoeff k t c f₁, twistCoeff k t c f₂, twistCoeff k t c f₃) ≠ (0, 0, 0) :=
    fun h0 ↦ hnotE ⟨hs₁.2.mp (congrArg Prod.fst h0),
      hs₂.2.mp (congrArg (fun p ↦ p.2.1) h0), hs₃.2.mp (congrArg (fun p ↦ p.2.2) h0)⟩
  have hsub_elim : ∀ {f g : F[X]}, f ∈ E ⊔ Submodule.span F {c} → g ∈ E ⊔ Submodule.span F {c} →
      twistCoeff k t c f ≠ 0 → g - (twistCoeff k t c g / twistCoeff k t c f) • f ∈ E := by
    intro f g hf hg ha
    have heq : g - (twistCoeff k t c g / twistCoeff k t c f) • f =
        (g - twistCoeff k t c g • c) -
        (twistCoeff k t c g / twistCoeff k t c f) • (f - twistCoeff k t c f • c) := by
      rw [smul_sub, smul_smul, div_mul_cancel₀ _ ha]; abel
    rw [heq]; exact Submodule.sub_mem _ (coeff_twistCoeff_spec ht hE hc0 hcdeg hg).1
      (Submodule.smul_mem _ _ (coeff_twistCoeff_spec ht hE hc0 hcdeg hf).1)
  have hmem_pair : ∀ (piv g h : F[X]), piv ∈ E ⊔ Submodule.span F {c} → piv ∉ E →
      g ∈ E → h ∈ E → Submodule.span F ({piv, g, h} : Set F[X]) =
        Submodule.span F ({f₁, f₂, f₃} : Set F[X]) →
      (g, h) ∈ (subspaceFinset F k E ×ˢ subspaceFinset F k E \ goodPairSubspaceSet F k t E) := by
    intro piv g h hpivR hpivE hgE hhE hsp
    rw [Finset.mem_sdiff, Finset.mem_product, mem_subspaceFinset_of_le hE,
      mem_subspaceFinset_of_le hE, mem_goodPairSubspaceSet]
    refine ⟨⟨hgE, hhE⟩, fun hgood ↦ ?_⟩
    have hgt := remark_reduction_E ht hE hEdim hc0 hcdeg hpivR hpivE hgE hhE hgood.2.2
    rw [hsp] at hgt; dsimp only at hdim; omega
  dsimp only [pivotMapE]
  by_cases ha₁ : twistCoeff k t c f₁ ≠ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha₁ h]
    exact ⟨hnot0, (mem_subspaceFinset_of_le hE).mpr hs₁.1,
      hmem_pair f₁ _ _ hf₁R (fun h ↦ ha₁ (hs₁.2.mpr h))
        (hsub_elim hf₁R hf₂R ha₁) (hsub_elim hf₁R hf₃R ha₁)
        (span_triple_pivot_eq _ _ f₁ f₂ f₃)⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha₁]
    have hf₁E : f₁ ∈ E := hs₁.2.mp (not_not.mp ha₁)
    by_cases ha₂ : twistCoeff k t c f₂ ≠ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha₂ h]
      refine ⟨hnot0, (mem_subspaceFinset_of_le hE).mpr hs₂.1,
        hmem_pair f₂ _ _ hf₂R (fun h ↦ ha₂ (hs₂.2.mpr h)) hf₁E (hsub_elim hf₂R hf₃R ha₂) ?_⟩
      nth_rw 1 [show f₁ = f₁ - (0 : F) • f₂ by simp]
      rw [span_triple_pivot_eq 0 (twistCoeff k t c f₃ / twistCoeff k t c f₂) f₂ f₁ f₃]
      congr 1; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha₂]
      have hf₂E : f₂ ∈ E := hs₂.2.mp (not_not.mp ha₂)
      refine ⟨hnot0, (mem_subspaceFinset_of_le hE).mpr hs₃.1,
        hmem_pair f₃ f₁ f₂ hf₃R (fun h ↦ hnotE ⟨hf₁E, hf₂E, h⟩) hf₁E hf₂E ?_⟩
      congr 1; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma card_badTripleESet_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k t : ℕ} (ht : 1 ≤ t) {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) :
    (badTripleESet F k E c).card ≤ (Fintype.card F ^ 3 - 1) * Fintype.card F ^ (k - 1) *
      ((subspaceFinset F k E ×ˢ subspaceFinset F k E \ goodPairSubspaceSet F k t E).card) := by
  let T : Finset ((F × F × F) × F[X] × F[X] × F[X]) :=
    (Finset.univ.erase (0, 0, 0)) ×ˢ (subspaceFinset F k E ×ˢ
      (subspaceFinset F k E ×ˢ subspaceFinset F k E \ goodPairSubspaceSet F k t E))
  have hle : (badTripleESet F k E c).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (pivotMapE k t c) (fun x hx ↦ ?_) pivotMapE_injOn
    have htarg := pivotMapE_mem_target ht hE hEdim hc0 hcdeg hx
    exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨htarg.1, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨htarg.2.1, htarg.2.2⟩⟩
  refine hle.trans_eq ?_
  simp only [T, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_prod, card_subspaceFinset hE, hEdim]; ring

private lemma bad_pair_card_le_code {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k t : ℕ} (hk : 17 ≤ k) (ht : 17 ≤ t) {E : Submodule F F[X]}
    (hE : E ≤ Polynomial.degreeLT F k) (hEdim : Module.finrank F E = k - 1) :
    (((subspaceFinset F k E ×ˢ subspaceFinset F k E \
        goodPairSubspaceSet F k t E).card : ℕ) : ℝ) ≤
      (Fintype.card F : ℝ) ^ (2 * (k - 1)) / (Fintype.card F : ℝ) ^ 5 := by
  have h1 := lem_subspace_density_transfer F (w := 7) (by omega) hE hEdim
    (lem_main_gcd_density F hk ht)
  rw [show ((7 : ℕ) : ℤ) - 2 = (5 : ℕ) by decide, zpow_natCast] at h1
  have hsub : goodPairSubspaceSet F k t E ⊆ subspaceFinset F k E ×ˢ subspaceFinset F k E := by
    rw [goodPairSubspaceSet_def]; exact @Finset.filter_subset _ _ (Classical.decPred _) _
  have hcardE2 : (subspaceFinset F k E ×ˢ subspaceFinset F k E).card =
      Fintype.card F ^ (2 * (k - 1)) := by
    rw [Finset.card_product, card_subspaceFinset hE, hEdim, ← pow_add, two_mul]
  have hdiff : ((subspaceFinset F k E ×ˢ subspaceFinset F k E \
      goodPairSubspaceSet F k t E).card : ℝ) =
      (Fintype.card F : ℝ) ^ (2 * (k - 1)) - ((goodPairSubspaceSet F k t E).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), hcardE2]
    push_cast; rfl
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hGE : (Fintype.card F : ℝ) ^ (2 * (k - 1)) * (1 - 1 / (Fintype.card F : ℝ) ^ 5) ≤
      ((goodPairSubspaceSet F k t E).card : ℝ) := by
    rw [mul_comm]; exact (le_div_iff₀ (pow_pos hqpos _)).mp h1
  rw [hdiff]; linarith [show (Fintype.card F : ℝ) ^ (2 * (k - 1)) -
    (Fintype.card F : ℝ) ^ (2 * (k - 1)) * (1 - 1 / (Fintype.card F : ℝ) ^ 5) =
    (Fintype.card F : ℝ) ^ (2 * (k - 1)) / (Fintype.card F : ℝ) ^ 5 by ring]

private lemma one_sub_mul_le_one_sub_pow_code {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_one_sub_pow_code hx0 hx1 n
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ (n + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
    exact (by push_cast; nlinarith [sq_nonneg x] :
      1 - ((n + 1 : ℕ) : ℝ) * x ≤ (1 - (n : ℝ) * x) * (1 - x)).trans hmul

/-- **General code-level probability transfer**: for any injective `α : ι → F`, `v : ι → Fˣ`,
`17 ≤ k`, `17 ≤ t`, `2 * k - 2 + t < Fintype.card ι`, `E ≤ Polynomial.degreeLT F k` of
dimension `k - 1`, and `c ≠ 0` of degree `k - 1 + t`, letting `R = E ⊔ span {c}`,
`C = R.map (grsFullEvalLinearMap α v)`, and `C₀ = E.map (grsFullEvalLinearMap α v)`:
1. Every triple in `C₀³` satisfies `finrank (schurCode (span {y₁, y₂, y₃}) C) ≤ 2 * k + 2`.
2. Initial and append accepted code triples fall in `C₀³` with probability `≥ 1 - 1 / q ^ 2`.
3. Over `k - 3` accepted rounds in `Ω_code`, all triples land in `C₀³` with probability
   `≥ (1 - 1 / q ^ 2) ^ (k - 3) ≥ 1 - (k - 3) / q ^ 2`. -/
theorem general_code_transfer (F : Type*) [Field F] [Fintype F] {ι : Type*} [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k t : ℕ} (hk : 17 ≤ k) (ht : 17 ≤ t)
    (hdim_bound : 2 * k - 2 + t < Fintype.card ι) {E : Submodule F F[X]}
    (hE : E ≤ Polynomial.degreeLT F k) (hEdim : Module.finrank F E = k - 1) {c : F[X]}
    (hc0 : c ≠ 0) (hcdeg : c.natDegree = k - 1 + t) :
    let ev := grsFullEvalLinearMap α v
    let C₀ := E.map ev
    let C := (E ⊔ Submodule.span F {c}).map ev
    let Ω := { x // x ∈ codeAcceptedInitialSet F ι k C } ×
      (Fin (k - 4) → { x // x ∈ codeAcceptedAppendSet F ι k C₀ C })
    let goodEvent : Finset Ω := @Finset.filter _
      (fun ω : Ω ↦ ω.1.1 ∈ codeTripleSet F ι C₀ ∧
        ∀ i : Fin (k - 4), (ω.2 i).1 ∈ codeTripleSet F ι C₀)
      (Classical.decPred _) Finset.univ
    (codeTripleSet F ι C₀ ⊆ codeAcceptedInitialSet F ι k C) ∧
    (codeTripleSet F ι C₀ ⊆ codeAcceptedAppendSet F ι k C₀ C) ∧
    (1 - 1 / (Fintype.card F : ℝ) ^ 2 ≤
      ((codeTripleSet F ι C₀).card : ℝ) / ((codeAcceptedInitialSet F ι k C).card : ℝ)) ∧
    (1 - 1 / (Fintype.card F : ℝ) ^ 2 ≤
      ((codeTripleSet F ι C₀).card : ℝ) / ((codeAcceptedAppendSet F ι k C₀ C).card : ℝ)) ∧
    (1 - ((k - 3 : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ 2 ≤
      (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ)) ∧
    ((1 - 1 / (Fintype.card F : ℝ) ^ 2) ^ (k - 3) ≤
      (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ)) := by
  classical
  intro ev C₀ C Ω goodEvent
  let R := E ⊔ Submodule.span F {c}
  have hR_card : R ≤ Polynomial.degreeLT F (Fintype.card ι) :=
    (sup_span_le_degreeLT_add (by omega : 1 ≤ k) hE hc0 hcdeg).trans
      (Polynomial.degreeLT_mono (by omega))
  have hE_card : E ≤ Polynomial.degreeLT F (Fintype.card ι) :=
    hE.trans (Polynomial.degreeLT_mono (by omega))
  have hinj := injectiveOn_degreeLT_grsFullEvalLinearMap hα v
  have hstep := step1_eval_injOn_mulSubspace hα v (by omega : 1 ≤ k)
    hdim_bound hE hc0 hcdeg
  have hsub_init : codeTripleSet F ι C₀ ⊆ codeAcceptedInitialSet F ι k C := by
    intro y hy; rw [mem_codeTripleSet] at hy
    obtain ⟨f₁, hf₁, hf₁eq⟩ := Submodule.mem_map.mp hy.1
    obtain ⟨f₂, hf₂, hf₂eq⟩ := Submodule.mem_map.mp hy.2.1
    obtain ⟨f₃, hf₃, hf₃eq⟩ := Submodule.mem_map.mp hy.2.2
    rw [mem_codeAcceptedInitialSet, ← hf₁eq, ← hf₂eq, ← hf₃eq]
    exact ⟨Submodule.mem_map_of_mem (Submodule.mem_sup_left hf₁),
      Submodule.mem_map_of_mem (Submodule.mem_sup_left hf₂),
      Submodule.mem_map_of_mem (Submodule.mem_sup_left hf₃),
      (hstep.1 f₁ f₂ f₃ hf₁ hf₂ hf₃).2.2⟩
  have hsub_app : codeTripleSet F ι C₀ ⊆ codeAcceptedAppendSet F ι k C₀ C := fun y hy ↦ by
    have hy' := mem_codeTripleSet.mp hy
    exact mem_codeAcceptedAppendSet.mpr ⟨hsub_init hy, hy'.1, hy'.2.1⟩
  have hcardC₀3 : (subspaceTripleSet F k E).card = (codeTripleSet F ι C₀).card := by
    refine Finset.card_bij (fun p _ ↦ (ev p.1, ev p.2.1, ev p.2.2)) ?_ ?_ ?_
    · intro p hp; rw [mem_subspaceTripleSet_of_le hE] at hp; rw [mem_codeTripleSet]
      exact ⟨Submodule.mem_map_of_mem hp.1, Submodule.mem_map_of_mem hp.2.1,
        Submodule.mem_map_of_mem hp.2.2⟩
    · intro p hp q hq heq; rw [mem_subspaceTripleSet_of_le hE] at hp hq
      exact Prod.ext (hinj (hE_card hp.1) (hE_card hq.1) (congrArg Prod.fst heq))
        (Prod.ext (hinj (hE_card hp.2.1) (hE_card hq.2.1) (congrArg (fun x ↦ x.2.1) heq))
          (hinj (hE_card hp.2.2) (hE_card hq.2.2) (congrArg (fun x ↦ x.2.2) heq)))
    · intro y hy; rw [mem_codeTripleSet] at hy
      obtain ⟨f₁, hf₁, h₁⟩ := Submodule.mem_map.mp hy.1
      obtain ⟨f₂, hf₂, h₂⟩ := Submodule.mem_map.mp hy.2.1
      obtain ⟨f₃, hf₃, h₃⟩ := Submodule.mem_map.mp hy.2.2
      exact ⟨(f₁, f₂, f₃), (mem_subspaceTripleSet_of_le hE).mpr ⟨hf₁, hf₂, hf₃⟩,
        Prod.ext h₁ (Prod.ext h₂ h₃)⟩
  let invC : (ι → F) → F[X] := fun y ↦
    if hy : y ∈ C then Classical.choose (Submodule.mem_map.mp hy) else 0
  have hinvC_spec : ∀ {y : ι → F}, y ∈ C → invC y ∈ R ∧ ev (invC y) = y := fun hy ↦ by
    dsimp only [invC]; split_ifs
    exact Classical.choose_spec (Submodule.mem_map.mp (by assumption))
  have hinvC_mem_E : ∀ {y : ι → F}, y ∈ C → (invC y ∈ E ↔ y ∈ C₀) := fun hy ↦ by
    obtain ⟨hmemR, hevy⟩ := hinvC_spec hy
    refine ⟨fun hE' ↦ hevy ▸ Submodule.mem_map_of_mem hE', fun hC₀ ↦ ?_⟩
    obtain ⟨e, heE, heev⟩ := Submodule.mem_map.mp hC₀
    exact (hinj (hR_card hmemR) (hE_card heE) (hevy.trans heev.symm)) ▸ heE
  have hbadInit_le :
      (codeAcceptedInitialSet F ι k C \ codeTripleSet F ι C₀).card ≤
        (badTripleESet F k E c).card := by
    refine Finset.card_le_card_of_injOn (fun y ↦ (invC y.1, invC y.2.1, invC y.2.2))
      (fun y hy ↦ ?_) (fun x hx y hy hxy ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_sdiff, mem_codeAcceptedInitialSet, mem_codeTripleSet] at hy
      rcases hy with ⟨⟨hy1, hy2, hy3, hdim⟩, hnot⟩
      obtain ⟨hR1, hev1⟩ := hinvC_spec hy1; obtain ⟨hR2, hev2⟩ := hinvC_spec hy2
      obtain ⟨hR3, hev3⟩ := hinvC_spec hy3
      rw [Finset.mem_coe, mem_badTripleESet]
      refine ⟨(mem_spanJoinFinset hE).mpr hR1, (mem_spanJoinFinset hE).mpr hR2,
        (mem_spanJoinFinset hE).mpr hR3, fun ⟨hE1, hE2, hE3⟩ ↦ hnot
          ⟨(hinvC_mem_E hy1).mp hE1, (hinvC_mem_E hy2).mp hE2, (hinvC_mem_E hy3).mp hE3⟩, ?_⟩
      have hmul := (hstep.2 (invC y.1) (invC y.2.1) (invC y.2.2) hR1 hR2 hR3).2
      rw [hev1, hev2, hev3] at hmul; exact hmul.trans hdim
    · rw [Finset.mem_coe, Finset.mem_sdiff, mem_codeAcceptedInitialSet] at hx hy
      exact Prod.ext
        ((hinvC_spec hx.1.1).2.symm.trans ((congrArg ev (congrArg Prod.fst hxy)).trans
          (hinvC_spec hy.1.1).2))
        (Prod.ext
          ((hinvC_spec hx.1.2.1).2.symm.trans ((congrArg ev (congrArg (fun p ↦ p.2.1) hxy)).trans
            (hinvC_spec hy.1.2.1).2))
          ((hinvC_spec hx.1.2.2.1).2.symm.trans
            ((congrArg ev (congrArg (fun p ↦ p.2.2) hxy)).trans (hinvC_spec hy.1.2.2.1).2)))
  have hinit_split : (codeAcceptedInitialSet F ι k C).card ≤
      (subspaceTripleSet F k E).card + (badTripleESet F k E c).card := by
    rw [← Finset.card_sdiff_add_card_eq_card hsub_init, add_comm, hcardC₀3]
    exact Nat.add_le_add_left hbadInit_le _
  have happ_le_init :
      (codeAcceptedAppendSet F ι k C₀ C).card ≤ (codeAcceptedInitialSet F ι k C).card := by
    rw [codeAcceptedAppendSet_def]
    exact Finset.card_le_card (@Finset.filter_subset _ _ (Classical.decPred _) _)
  let q : ℝ := Fintype.card F
  have hq2 : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card
  have hqpos : (0 : ℝ) < q := by linarith
  have hE3 : (subspaceTripleSet F k E).card = Fintype.card F ^ (3 * (k - 1)) := by
    rw [card_subspaceTripleSet hE, hEdim]
  have hG_bound : ((badTripleESet F k E c).card : ℝ) ≤
      ((q ^ 3 - 1) / q ^ 5) * ((subspaceTripleSet F k E).card : ℝ) := by
    have hqpow1 : 1 ≤ Fintype.card F ^ 3 := Nat.one_le_pow _ _ Fintype.card_pos
    have hG_real : ((badTripleESet F k E c).card : ℝ) ≤
        (q ^ 3 - 1) * q ^ (k - 1) * (((subspaceFinset F k E ×ˢ subspaceFinset F k E \
          goodPairSubspaceSet F k t E).card : ℕ) : ℝ) := by
      have hr : ((badTripleESet F k E c).card : ℝ) ≤ (((Fintype.card F ^ 3 - 1) *
          Fintype.card F ^ (k - 1) * ((subspaceFinset F k E ×ˢ subspaceFinset F k E \
            goodPairSubspaceSet F k t E).card) : ℕ) : ℝ) := by
        exact_mod_cast card_badTripleESet_le (by omega : 1 ≤ t) hE hEdim hc0 hcdeg
      push_cast [hqpow1] at hr; exact hr
    have hq3_nn : 0 ≤ (q ^ 3 - 1) * q ^ (k - 1) := by
      have : (1 : ℝ) ≤ q ^ 3 := one_le_pow₀ (by linarith); positivity
    refine hG_real.trans ((mul_le_mul_of_nonneg_left (bad_pair_card_le_code hk ht hE hEdim)
      hq3_nn).trans_eq ?_)
    rw [hE3]; push_cast
    rw [show 3 * (k - 1) = (k - 1) + 2 * (k - 1) by omega, pow_add]; ring
  have hmul_ineq : (q ^ 2 - 1) * ((badTripleESet F k E c).card : ℝ) ≤
      ((subspaceTripleSet F k E).card : ℝ) := by
    have hcoeff : (q ^ 2 - 1) * ((q ^ 3 - 1) / q ^ 5) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (pow_pos hqpos 5)]; nlinarith [sq_nonneg q]
    calc (q ^ 2 - 1) * ((badTripleESet F k E c).card : ℝ)
      _ ≤ (q ^ 2 - 1) * (((q ^ 3 - 1) / q ^ 5) * ((subspaceTripleSet F k E).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hG_bound (by nlinarith)
      _ = ((q ^ 2 - 1) * ((q ^ 3 - 1) / q ^ 5)) * ((subspaceTripleSet F k E).card : ℝ) := by ring
      _ ≤ ((subspaceTripleSet F k E).card : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hden_pos : (0 : ℝ) < (((subspaceTripleSet F k E).card +
      (badTripleESet F k E c).card : ℕ) : ℝ) := by
    push_cast; rw [hE3]; exact_mod_cast add_pos_of_pos_of_nonneg (pow_pos Fintype.card_pos _)
      (Nat.zero_le _)
  have hp_poly : 1 - 1 / q ^ 2 ≤ ((subspaceTripleSet F k E).card : ℝ) /
      (((subspaceTripleSet F k E).card + (badTripleESet F k E c).card : ℕ) : ℝ) := by
    rw [show (1 - 1 / q ^ 2 : ℝ) = (q ^ 2 - 1) / q ^ 2 by field_simp [hqpos.ne'],
      div_le_div_iff₀ (pow_pos hqpos 2) hden_pos]
    push_cast; linarith
  have hC₀3_pos : (0 : ℝ) < ((codeTripleSet F ι C₀).card : ℝ) := by
    rw [← hcardC₀3, hE3]; exact_mod_cast pow_pos Fintype.card_pos _
  have hinit_pos : (0 : ℝ) < ((codeAcceptedInitialSet F ι k C).card : ℝ) :=
    lt_of_lt_of_le hC₀3_pos (by exact_mod_cast Finset.card_le_card hsub_init)
  have happ_pos : (0 : ℝ) < ((codeAcceptedAppendSet F ι k C₀ C).card : ℝ) :=
    lt_of_lt_of_le hC₀3_pos (by exact_mod_cast Finset.card_le_card hsub_app)
  have hp₀ : 1 - 1 / q ^ 2 ≤
      ((codeTripleSet F ι C₀).card : ℝ) / ((codeAcceptedInitialSet F ι k C).card : ℝ) := by
    refine hp_poly.trans ?_; rw [← hcardC₀3]
    exact div_le_div_of_nonneg_left (by positivity) hinit_pos (by exact_mod_cast hinit_split)
  have hp₁ : 1 - 1 / q ^ 2 ≤
      ((codeTripleSet F ι C₀).card : ℝ) / ((codeAcceptedAppendSet F ι k C₀ C).card : ℝ) :=
    hp₀.trans
      (div_le_div_of_nonneg_left (by positivity) happ_pos (by exact_mod_cast happ_le_init))
  let GoodProd := { x // x ∈ codeTripleSet F ι C₀ } ×
    (Fin (k - 4) → { x // x ∈ codeTripleSet F ι C₀ })
  have hbij : goodEvent.card = Fintype.card GoodProd := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun ω hω ↦
        (⟨ω.1.1, (@Finset.mem_filter _ _ (Classical.decPred _)).mp hω |>.2.1⟩,
         fun i ↦ ⟨(ω.2 i).1, (@Finset.mem_filter _ _ (Classical.decPred _)).mp hω |>.2.2 i⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1.1) h))
        (funext fun i ↦ Subtype.ext (congrArg (fun p ↦ (p.2 i).1) h)))
      (fun ⟨x₀, f⟩ _ ↦ ⟨(⟨x₀.1, hsub_init x₀.2⟩, fun i ↦ ⟨(f i).1, hsub_app (f i).2⟩),
        (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨Finset.mem_univ _, x₀.2,
          fun i ↦ (f i).2⟩, by ext <;> rfl⟩)
  have hratio : (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ) =
      (((codeTripleSet F ι C₀).card : ℝ) / ((codeAcceptedInitialSet F ι k C).card : ℝ)) *
      (((codeTripleSet F ι C₀).card : ℝ) / ((codeAcceptedAppendSet F ι k C₀ C).card : ℝ)) ^
        (k - 4) := by
    rw [hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]
    push_cast; rw [div_pow, div_mul_div_comm]
  have hinv_le : 1 / q ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hprod_ge : (1 - 1 / q ^ 2) ^ (k - 3) ≤ (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ) := by
    rw [hratio, show k - 3 = 1 + (k - 4) by omega, pow_add, pow_one]
    exact mul_le_mul hp₀ (pow_le_pow_left₀ (by linarith) hp₁ (k - 4))
      (pow_nonneg (by linarith) _) (div_nonneg (by positivity) (by positivity))
  have hbern := one_sub_mul_le_one_sub_pow_code (div_nonneg zero_le_one (by positivity)) hinv_le
    (k - 3)
  rw [mul_one_div] at hbern
  exact ⟨hsub_init, hsub_app, hp₀, hp₁, hbern.trans hprod_ge, hprod_ge⟩

/-- **Step 1 Case 1 code-level transfer (`One_file.tex:L1090`, `thm:main thm*`,
`rem:recoveringE`)**: when `17 ≤ k`, `17 ≤ t`, `2 * k - 2 + t < Fintype.card ι`, `h : Fin k`, and
`η ≠ 0`, for `C = tgrsCode α v ![h] ![t] ![η]` and `C₀ = (monomialOmit F k {(h : ℕ)}).map ev`, all
polynomial Algorithm 1, triple acceptance (`≥ 1 - 1 / q ^ 2`), append acceptance, and
`(k - 3)`-round union bounds transfer directly to `C³` without requiring
`2 * k - 2 + 2 * t < Fintype.card ι`. -/
theorem step1_case1_code_transfer (F : Type*) [Field F] [Fintype F] {ι : Type*} [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k t : ℕ} (hk : 17 ≤ k) (ht : 17 ≤ t)
    (hdim_bound : 2 * k - 2 + t < Fintype.card ι) (h : Fin k) {η : F} (hη : η ≠ 0) :
    let ev := grsFullEvalLinearMap α v
    let C₀ := (Polynomial.monomialOmit F k {(h : ℕ)}).map ev
    let C := tgrsCode α v (![h] : Fin 1 → Fin k) ![t] ![η]
    let Ω := { x // x ∈ codeAcceptedInitialSet F ι k C } ×
      (Fin (k - 4) → { x // x ∈ codeAcceptedAppendSet F ι k C₀ C })
    let goodEvent : Finset Ω := @Finset.filter _
      (fun ω : Ω ↦ ω.1.1 ∈ codeTripleSet F ι C₀ ∧
        ∀ i : Fin (k - 4), (ω.2 i).1 ∈ codeTripleSet F ι C₀)
      (Classical.decPred _) Finset.univ
    (codeTripleSet F ι C₀ ⊆ codeAcceptedInitialSet F ι k C) ∧
    (codeTripleSet F ι C₀ ⊆ codeAcceptedAppendSet F ι k C₀ C) ∧
    (1 - 1 / (Fintype.card F : ℝ) ^ 2 ≤
      ((codeTripleSet F ι C₀).card : ℝ) / ((codeAcceptedInitialSet F ι k C).card : ℝ)) ∧
    (1 - 1 / (Fintype.card F : ℝ) ^ 2 ≤
      ((codeTripleSet F ι C₀).card : ℝ) / ((codeAcceptedAppendSet F ι k C₀ C).card : ℝ)) ∧
    (1 - ((k - 3 : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ 2 ≤
      (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ)) ∧
    ((1 - 1 / (Fintype.card F : ℝ) ^ 2) ^ (k - 3) ≤
      (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ)) := by
  intro ev C₀ C Ω goodEvent
  let M := Polynomial.monomialOmit F k {(h : ℕ)}
  let c : F[X] := Polynomial.X ^ (h : ℕ) + Polynomial.C η * Polynomial.X ^ (k - 1 + t)
  have hM : M ≤ Polynomial.degreeLT F k := Polynomial.monomialOmit_le_degreeLT k {(h : ℕ)}
  have hMdim : Module.finrank F M = k - 1 := Polynomial.finrank_monomialOmit_singleton h.isLt
  have hlt_deg : ((Polynomial.X : F[X]) ^ (h : ℕ)).degree <
      (Polynomial.C η * Polynomial.X ^ (k - 1 + t)).degree := by
    rw [Polynomial.degree_C_mul_X_pow _ hη, Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr (by have := h.isLt; omega)
  have hcdeg : c.natDegree = k - 1 + t := by
    dsimp only [c]
    rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt_deg,
      Polynomial.natDegree_C_mul_X_pow (k - 1 + t) η hη]
  have hc0 : c ≠ 0 := by
    intro h0; have hne : k - 1 + t ≠ (h : ℕ) := by have := h.isLt; omega
    have hc' : c.coeff (k - 1 + t) = 0 := by rw [h0, Polynomial.coeff_zero]
    dsimp only [c] at hc'; exact hη (by simpa [Polynomial.coeff_X_pow, hne] using hc')
  have hCeq : C = (M ⊔ Submodule.span F {c}).map ev := by
    dsimp only [C, M, c]; rw [tgrsCode_def, ← tgrsPolySubspace_singleton_eq_monomialOmit_sup]
  have hgen := general_code_transfer F hα v hk ht hdim_bound hM hMdim hc0 hcdeg
  dsimp only at hgen
  rw [← hCeq] at hgen
  exact hgen

private theorem exists_sup_span_of_finrank_add_one {F : Type*} [Field F]
    {A B : Submodule F F[X]} (hAB : A ≤ B) [FiniteDimensional F B]
    (hdim : Module.finrank F A + 1 = Module.finrank F B) :
    ∃ c' ∈ B, c' ∉ A ∧ B = A ⊔ Submodule.span F {c'} := by
  have hlt : A < B := lt_of_le_of_ne hAB fun heq ↦ by rw [heq] at hdim; omega
  obtain ⟨c', hc'B, hc'A⟩ : ∃ c' ∈ B, c' ∉ A := by
    by_contra hnone; push Not at hnone; exact hlt.ne (le_antisymm hAB fun b hb ↦ hnone b hb)
  have hsub_le : A ⊔ Submodule.span F {c'} ≤ B := sup_le hAB (Submodule.span_le.mpr (by simpa))
  have : FiniteDimensional F (A ⊔ Submodule.span F {c'} : Submodule F F[X]) :=
    Submodule.finiteDimensional_of_le hsub_le
  have hlt_A : A < A ⊔ Submodule.span F {c'} := lt_of_le_of_ne le_sup_left fun heq ↦
    hc'A (heq.symm ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt_A
  have h2 := Submodule.finrank_mono hsub_le
  exact ⟨c', hc'B, hc'A, (Submodule.eq_of_le_of_finrank_eq hsub_le (by omega)).symm⟩

/-- **Step 1 Case 2 shortened code-level transfer (`One_file.tex:L1091`, `L1050-1069`)**: under
`17 ≤ k - I.card`, `17 ≤ t`, `I.card ≤ k - 1`, `t ≤ Fintype.card ι - k`,
`2 * k - 2 + t - Fintype.card ι < I.card`, and the Section 5.1 `codim = 1` case where
`shortenedPolySubspace (vanishingPoly α I) M` has codimension `1` in
`p_I * F[X]_{< k - |I|}` and `shorten C {x | x ∉ I}` preserves expected dimension `k - I.card`,
all code-level Algorithm 1 acceptance bounds and `(k - I.card - 3)`-round union bounds transfer
to `shorten C {x | x ∉ I}`. -/
theorem step1_case2_shorten_transfer (F : Type*) [Field F] [Fintype F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k t : ℕ} (ht : 17 ≤ t)
    (h : Fin k) {η : F} (hη : η ≠ 0) (I : Finset ι) (hI : I.card ≤ k - 1)
    (hkI : 17 ≤ k - I.card) (htn : t ≤ Fintype.card ι - k)
    (hcase2 : 2 * k - 2 + t - Fintype.card ι < I.card)
    (hcodimG : Module.finrank F
        (shortenedPolySubspace (vanishingPoly α I) (Polynomial.monomialOmit F k {(h : ℕ)})) + 1 =
      k - I.card)
    (hcodimC : Module.finrank F
        (shorten (tgrsCode α v (![h] : Fin 1 → Fin k) ![t] ![η]) {x | x ∉ I}) =
      k - I.card) :
    let k' := k - I.card
    let C := tgrsCode α v (![h] : Fin 1 → Fin k) ![t] ![η]
    let C_I := shorten C {x | x ∉ I}
    let C₀_I := shorten ((Polynomial.monomialOmit F k {(h : ℕ)}).map
      (grsFullEvalLinearMap α v)) {x | x ∉ I}
    let Ω := { x // x ∈ codeAcceptedInitialSet F ({x | x ∉ I} : Set ι) k' C_I } ×
      (Fin (k' - 4) → { x // x ∈ codeAcceptedAppendSet F ({x | x ∉ I} : Set ι) k' C₀_I C_I })
    let goodEvent : Finset Ω := @Finset.filter _
      (fun ω : Ω ↦ ω.1.1 ∈ codeTripleSet F ({x | x ∉ I} : Set ι) C₀_I ∧
        ∀ i : Fin (k' - 4), (ω.2 i).1 ∈ codeTripleSet F ({x | x ∉ I} : Set ι) C₀_I)
      (Classical.decPred _) Finset.univ
    (codeTripleSet F ({x | x ∉ I} : Set ι) C₀_I ⊆
      codeAcceptedInitialSet F ({x | x ∉ I} : Set ι) k' C_I) ∧
    (codeTripleSet F ({x | x ∉ I} : Set ι) C₀_I ⊆
      codeAcceptedAppendSet F ({x | x ∉ I} : Set ι) k' C₀_I C_I) ∧
    (1 - 1 / (Fintype.card F : ℝ) ^ 2 ≤
      ((codeTripleSet F ({x | x ∉ I} : Set ι) C₀_I).card : ℝ) /
        ((codeAcceptedInitialSet F ({x | x ∉ I} : Set ι) k' C_I).card : ℝ)) ∧
    (1 - 1 / (Fintype.card F : ℝ) ^ 2 ≤
      ((codeTripleSet F ({x | x ∉ I} : Set ι) C₀_I).card : ℝ) /
        ((codeAcceptedAppendSet F ({x | x ∉ I} : Set ι) k' C₀_I C_I).card : ℝ)) ∧
    (1 - ((k' - 3 : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ 2 ≤
      (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ)) ∧
    ((1 - 1 / (Fintype.card F : ℝ) ^ 2) ^ (k' - 3) ≤
      (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ)) := by
  intro k' C C_I C₀_I Ω goodEvent
  let α_I : ({x | x ∉ I} : Set ι) → F := fun j ↦ α j.1
  let v_I := shortenGRSMultiplier hα v I
  let ev_I := grsFullEvalLinearMap α_I v_I
  let p := vanishingPoly α I
  have hp0 : p ≠ 0 := vanishingPoly_ne_zero α I
  let M := Polynomial.monomialOmit F k {(h : ℕ)}
  let P := tgrsPolySubspace (![h] : Fin 1 → Fin k) ![t] ![η]
  let E' := M.comap (LinearMap.mulLeft F p)
  let R' := P.comap (LinearMap.mulLeft F p)
  have hcard_sub : Fintype.card ({x | x ∉ I} : Set ι) = Fintype.card ι - I.card := by
    convert Fintype.card_compl_set (I : Set ι); exact (Fintype.card_coe I).symm
  have hα_I : Function.Injective α_I := fun j₁ j₂ hj ↦ Subtype.ext (hα hj)
  have hE'_deg : E' ≤ Polynomial.degreeLT F k' := fun g hg ↦ by
    rw [← vanishingPoly_mul_mem_degreeLT_iff α I k g]
    exact Polynomial.monomialOmit_le_degreeLT k {(h : ℕ)} hg
  have hE'dim : Module.finrank F E' = k' - 1 := by
    have h1 : Module.finrank F (shortenedPolySubspace p M) = Module.finrank F E' := by
      rw [shortenedPolySubspace_eq_map_comap', finrank_map_mulLeft hp0]
    have h2 : Module.finrank F (shortenedPolySubspace p M) + 1 = k' := hcodimG
    omega
  have hP_deg : P ≤ Polynomial.degreeLT F (k + t) :=
    tgrsPolySubspace_le_degreeLT (fun r ↦ by fin_cases r; dsimp; omega)
      (fun r ↦ by fin_cases r; exact le_rfl) ![η]
  have hR'_deg : R' ≤ Polynomial.degreeLT F (k' + t) := fun g hg ↦ by
    have hmul := (vanishingPoly_mul_mem_degreeLT_iff α I (k + t) g).mp (hP_deg hg)
    rwa [show k + t - I.card = k' + t by omega] at hmul
  have : FiniteDimensional F R' := Module.Finite.of_injective
    (Submodule.inclusion hR'_deg) (Submodule.inclusion_injective hR'_deg)
  have hCI_eq : C_I = R'.map ev_I := by
    dsimp only [C_I, C, P, R', ev_I, α_I, v_I]
    rw [tgrsCode_def, shorten_eval_eq_map_shortenedPolySubspace]
  have hC₀I_eq : C₀_I = E'.map ev_I := by
    dsimp only [C₀_I, M, E', ev_I, α_I, v_I]; rw [shorten_eval_eq_map_shortenedPolySubspace]
  have hR'_dim : Module.finrank F E' + 1 = Module.finrank F R' := by
    have hle1 : k' ≤ Module.finrank F R' := by
      have hmap := Submodule.finrank_map_le ev_I R'
      rw [← hCI_eq, hcodimC] at hmap; exact hmap
    have hdiagk :=
      sec51_shortened_diagram (F := F) (by omega : 1 ≤ t) h η α I
    have h2 : Module.finrank F (shortenedPolySubspace p P) = Module.finrank F R' := by
      rw [shortenedPolySubspace_eq_map_comap', finrank_map_mulLeft hp0]
    have h3 : Module.finrank F (shortenedPolySubspace p M) = Module.finrank F E' := by
      rw [shortenedPolySubspace_eq_map_comap', finrank_map_mulLeft hp0]
    have hcod := hdiagk.2.2.2.2.1
    dsimp only [p, M, P] at h2 h3
    omega
  obtain ⟨c', hc'R, hc'E, hR'_sup⟩ := exists_sup_span_of_finrank_add_one
    (Submodule.comap_mono (by
      change M ≤ P; dsimp only [M, P]
      rw [tgrsPolySubspace_singleton_eq_monomialOmit_sup]; exact le_sup_left))
    hR'_dim
  have hc'0 : c' ≠ 0 := fun h0 ↦ hc'E (h0 ▸ Submodule.zero_mem E')
  have hc'deg : c'.natDegree = k' - 1 + t := by
    let c : F[X] := Polynomial.X ^ (h : ℕ) + Polynomial.C η * Polynomial.X ^ (k - 1 + t)
    have hlt_deg : ((Polynomial.X : F[X]) ^ (h : ℕ)).degree <
        (Polynomial.C η * Polynomial.X ^ (k - 1 + t)).degree := by
      rw [Polynomial.degree_C_mul_X_pow _ hη, Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr (by have := h.isLt; omega)
    have hcdeg : c.natDegree = k - 1 + t := by
      dsimp only [c]
      rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt_deg,
        Polynomial.natDegree_C_mul_X_pow (k - 1 + t) η hη]
    have hc0 : c ≠ 0 := fun h0 ↦ by
      have hne : k - 1 + t ≠ (h : ℕ) := by have := h.isLt; omega
      have hc' : c.coeff (k - 1 + t) = 0 := by rw [h0, Polynomial.coeff_zero]
      dsimp only [c] at hc'; exact hη (by simpa [Polynomial.coeff_X_pow, hne] using hc')
    have hpc'_P : p * c' ∈ M ⊔ Submodule.span F {c} :=
      (tgrsPolySubspace_singleton_eq_monomialOmit_sup h t η) ▸ hc'R
    obtain ⟨e, heM, s, hs, hpeq⟩ := Submodule.mem_sup.mp hpc'_P
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
    have ha0 : a ≠ 0 := fun h0 ↦ hc'E (by
      change p * c' ∈ M; rw [← hpeq, h0, zero_smul, add_zero]; exact heM)
    have hac0 : a • c ≠ 0 := smul_ne_zero ha0 hc0
    have hacdeg : (a • c).natDegree = k - 1 + t := by
      rw [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.natDegree_C_mul ha0, hcdeg]
    have hmul_deg : (p * c').natDegree = k - 1 + t := by
      by_cases he0 : e = 0
      · rw [← hpeq, he0, zero_add, hacdeg]
      · have hed : e.natDegree < k := (Polynomial.natDegree_lt_iff_degree_lt he0).mpr
          (Polynomial.mem_degreeLT.mp (Polynomial.monomialOmit_le_degreeLT k {(h : ℕ)} heM))
        have hlt : e.degree < (a • c).degree := by
          rw [Polynomial.degree_eq_natDegree he0, Polynomial.degree_eq_natDegree hac0,
            Nat.cast_lt]
          omega
        rw [← hpeq, Polynomial.natDegree_add_eq_right_of_degree_lt hlt, hacdeg]
    rw [Polynomial.natDegree_mul hp0 hc'0, natDegree_vanishingPoly] at hmul_deg
    omega
  have hdim_bound' : 2 * k' - 2 + t < Fintype.card ({x | x ∉ I} : Set ι) := by
    rw [hcard_sub]; omega
  have hgen := general_code_transfer F hα_I v_I hkI ht hdim_bound' hE'_deg hE'dim hc'0 hc'deg
  dsimp only at hgen
  rw [← hR'_sup, ← hCI_eq, ← hC₀I_eq] at hgen
  exact hgen

end Step1CodeTransfer

end Papers.arxiv_2412_15160

end
