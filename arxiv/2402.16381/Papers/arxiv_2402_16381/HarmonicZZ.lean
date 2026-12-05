module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyes Aberaouze, Mohamed Boucetta,
   "Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left
   invariant Lorentzian metric", arXiv:2402.16381, https://arxiv.org/abs/2402.16381. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16381.HarmonicSL2

/-!
# Harmonic Curvature of Lorentzian Lie Algebras of Type `{n-2, z\bar{z}}`

Formalizes Section 4 of Aberaouze–Boucetta (`arXiv:2402.16381v1`):
- Single-eigenspace Codazzi structure `\eqref{brzz}` (`codazzi_zz_single_structure`),
  Proposition L1280 (`ricciBilin_zz_self_e`, `zz_u0_ne_zero`), and Proposition `\ref{jacobizz}`
  (`jacobi_zz_vanishing`).
- Proposition L1402 (`exists_isMetricLieEquiv_sl2_of_zz`), Theorem `\ref{mainbiszz}`
  (`hasHarmonicCurvature_zz_singleEigenvalue_iff`), and a 5D non-Ricci-parallel product witness.
-/

public section

open Matrix Module

noncomputable section

namespace Papers.arxiv_2402_16381

/-! ### 3. Codazzi Structure `\eqref{brzz}`, Propositions L1280 & `\ref{jacobizz}` -/

section ZZStructureAndJacobi

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- Single-eigenspace (`r = 1`) Codazzi bracket structure `\eqref{brzz}` (`main.tex:1271-1273`)
derived directly from `forall_codazziBracketEq_iff_pair`. -/
theorem codazzi_zz_single_structure {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    {F : L →ₗ[ℝ] L} {H : Submodule ℝ L} {e eb : L} {α a b : ℝ}
    (hb : b ≠ 0) (htop : H ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u ∈ H, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1)
    (hFH : ∀ u ∈ H, F u = α • u) (hFe : F e = a • e - b • eb) (hFeb : F eb = b • e + a • eb)
    (hCod : IsCodazziOp g hg.nondegenerate F) :
    let om := ((a - α) ^ 2 - b ^ 2) / (4 * b ^ 2)
    let ρ := (a - α) / (2 * b)
    (∀ u ∈ H, ∀ v ∈ H, ⁅u, v⁆ ∈ H) ∧ ⁅e, eb⁆ ∈ H ∧
    ∃ (H_sub : LieSubalgebra ℝ L) (A B : H_sub →ₗ[ℝ] H_sub),
      H_sub.toSubmodule = H ∧
      IsGSkewAdjoint (subalgebraBilin g H_sub) A ∧
      IsGSkewAdjoint (subalgebraBilin g H_sub) B ∧
      (∀ u : H_sub, ⁅e, (u : L)⁆ = (om * g u ⁅e, eb⁆) • e + (ρ * g u ⁅e, eb⁆) • eb + (A u : L)) ∧
      (∀ u : H_sub, ⁅eb, (u : L)⁆ =
        (ρ * g u ⁅e, eb⁆) • e - (om * g u ⁅e, eb⁆) • eb + (B u : L)) := by
  intro om ρ
  have hD : IsZZEigenspaceDecomp g F (fun _ : Unit ↦ H) e eb (fun _ : Unit ↦ α) a b :=
    (isZZEigenspaceDecomp_iff g F (fun _ : Unit ↦ H) e eb (fun _ : Unit ↦ α) a b).mpr
      ⟨hCod.1, hb, fun _ _ _ ↦ Subsingleton.elim _ _, by simpa using htop,
        fun _ ↦ horth, hee, heb, heeb, fun _ ↦ hFH, hFe, hFeb⟩
  have hmemH : ∀ x : L, x ∈ H ↔ g x e = 0 ∧ g x eb = 0 := fun x ↦ by
    simpa using hD.mem_iSup_iff hg.symm x
  have hsubH : ∀ x : L, x - g x eb • e - g x e • eb ∈ H := fun x ↦ by
    simpa using hD.sub_mem_iSup hg.symm x
  have hC : ∀ x y z : L, codazziBracketEq g F x y z :=
    ((isCodazziOp_iff_codazziBracketEq hg.nondegenerate F).mp hCod).2
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hH_lie : ∀ u ∈ H, ∀ v ∈ H, ⁅u, v⁆ ∈ H := by
    intro u hu v hv
    have c1 := hC u v e; have c2 := hC u v eb
    rw [codazziBracketEq_def, hFH u hu, hFH v hv, hFe] at c1
    rw [codazziBracketEq_def, hFH u hu, hFH v hv, hFeb] at c2
    simp only [smul_lie, lie_smul, map_sub, map_add, map_smul,
      LinearMap.smul_apply, smul_eq_mul] at c1 c2
    have h1 : (a - α) * g ⁅u, v⁆ e = b * g ⁅u, v⁆ eb := by linarith
    have h2 : (a - α) * g ⁅u, v⁆ eb = -b * g ⁅u, v⁆ e := by linarith
    have hpos : 0 < (a - α) ^ 2 + b ^ 2 := by positivity
    have hsum : ((a - α) ^ 2 + b ^ 2) * g ⁅u, v⁆ e = 0 := by
      linear_combination (a - α) * h1 + b * h2
    have he0 : g ⁅u, v⁆ e = 0 := (mul_eq_zero.mp hsum).resolve_left hpos.ne'
    have heb0 : g ⁅u, v⁆ eb = 0 := by
      rw [he0, mul_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hb
    exact (hmemH ⁅u, v⁆).mpr ⟨he0, heb0⟩
  have hu0H : ⁅e, eb⁆ ∈ H := by
    have c1 := hC e eb e; have c2 := hC e eb eb
    rw [codazziBracketEq_def, hFe, hFeb] at c1 c2
    have hskew : ⁅eb, e⁆ = -⁅e, eb⁆ := (lie_skew eb e).symm
    simp only [lie_self, sub_lie, add_lie, lie_add, smul_lie, lie_smul,
      hskew, map_zero, map_neg, map_sub, map_add, map_smul,
      LinearMap.zero_apply, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul] at c1 c2
    have h1 : 4 * b * g ⁅e, eb⁆ eb = 0 := by linarith
    have h2 : 4 * b * g ⁅e, eb⁆ e = 0 := by linarith
    exact (hmemH ⁅e, eb⁆).mpr ⟨(mul_eq_zero.mp (by linarith : b * g ⁅e, eb⁆ e = 0)).resolve_left hb,
      (mul_eq_zero.mp (by linarith : b * g ⁅e, eb⁆ eb = 0)).resolve_left hb⟩
  let H_sub : LieSubalgebra ℝ L :=
    { H with lie_mem' := fun {u v} hu hv ↦ hH_lie u hu v hv }
  have hcoeff : ∀ u ∈ H,
      g ⁅e, u⁆ eb = om * g u ⁅e, eb⁆ ∧ g ⁅e, u⁆ e = ρ * g u ⁅e, eb⁆ ∧
      g ⁅eb, u⁆ eb = ρ * g u ⁅e, eb⁆ ∧ g ⁅eb, u⁆ e = -om * g u ⁅e, eb⁆ := by
    intro u hu
    have gu0 : g ⁅e, eb⁆ u = g u ⁅e, eb⁆ := hg.symm.eq _ _
    have hsk1 : ⁅eb, e⁆ = -⁅e, eb⁆ := (lie_skew eb e).symm
    have hsk2 : ⁅u, e⁆ = -⁅e, u⁆ := (lie_skew u e).symm
    have hsk3 : ⁅u, eb⁆ = -⁅eb, u⁆ := (lie_skew u eb).symm
    have c0 := hC e eb u; have c1 := hC e u e; have c2 := hC eb u eb; have c3 := hC e u eb
    rw [codazziBracketEq_def, hFe, hFeb, hFH u hu] at c0 c3
    rw [codazziBracketEq_def, hFe, hFH u hu] at c1
    rw [codazziBracketEq_def, hFeb, hFH u hu] at c2
    simp only [lie_self, sub_lie, add_lie, lie_add, smul_lie, lie_smul,
      hsk1, hsk2, hsk3, map_zero, map_neg, map_sub, map_add, map_smul,
      LinearMap.zero_apply, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, gu0] at c0 c1 c2 c3
    have haa : a - α = 2 * b * ρ := by simp only [ρ]; field_simp
    have hom4 : 4 * om = 4 * ρ ^ 2 - 1 := by simp only [om, ρ]; field_simp; ring
    have eq0 : g ⁅e, u⁆ e + g ⁅eb, u⁆ eb = 2 * ρ * g u ⁅e, eb⁆ := by
      have h : b * (g ⁅e, u⁆ e + g ⁅eb, u⁆ eb - 2 * ρ * g u ⁅e, eb⁆) = 0 := by
        linear_combination (1 / 2 : ℝ) * c0 + g u ⁅e, eb⁆ * haa
      linarith [(mul_eq_zero.mp h).resolve_left hb]
    have eq1 : 4 * ρ * g ⁅e, u⁆ e - 3 * g ⁅e, u⁆ eb + g ⁅eb, u⁆ e = g u ⁅e, eb⁆ := by
      have h : b * (4 * ρ * g ⁅e, u⁆ e - 3 * g ⁅e, u⁆ eb + g ⁅eb, u⁆ e - g u ⁅e, eb⁆) = 0 := by
        linear_combination c1 - 2 * g ⁅e, u⁆ e * haa
      linarith [(mul_eq_zero.mp h).resolve_left hb]
    have eq2 : 3 * g ⁅eb, u⁆ e - g ⁅e, u⁆ eb + 4 * ρ * g ⁅eb, u⁆ eb = g u ⁅e, eb⁆ := by
      have h : b * (3 * g ⁅eb, u⁆ e - g ⁅e, u⁆ eb + 4 * ρ * g ⁅eb, u⁆ eb - g u ⁅e, eb⁆) = 0 := by
        linear_combination c2 - 2 * g ⁅eb, u⁆ eb * haa
      linarith [(mul_eq_zero.mp h).resolve_left hb]
    have eq3 : g ⁅e, u⁆ e + ρ * (g ⁅e, u⁆ eb + g ⁅eb, u⁆ e) = ρ * g u ⁅e, eb⁆ := by
      have h : b * (g ⁅e, u⁆ e + ρ * (g ⁅e, u⁆ eb + g ⁅eb, u⁆ e) - ρ * g u ⁅e, eb⁆) = 0 := by
        linear_combination
          (1 / 2 : ℝ) * c3 - (1 / 2 : ℝ) * (g ⁅e, u⁆ eb + g ⁅eb, u⁆ e - g u ⁅e, eb⁆) * haa
      linarith [(mul_eq_zero.mp h).resolve_left hb]
    have hdiff : g ⁅e, u⁆ eb + g ⁅eb, u⁆ e = 2 * ρ * (g ⁅e, u⁆ e - g ⁅eb, u⁆ eb) := by
      linarith [eq1, eq2]
    have hx2 : g ⁅e, u⁆ e = ρ * g u ⁅e, eb⁆ := by
      have hpos : 0 < 1 + 4 * ρ ^ 2 := by positivity
      have h : (1 + 4 * ρ ^ 2) * (g ⁅e, u⁆ e - ρ * g u ⁅e, eb⁆) = 0 := by
        linear_combination eq3 - ρ * hdiff + 2 * ρ ^ 2 * eq0
      linarith [(mul_eq_zero.mp h).resolve_left hpos.ne']
    have hy1 : g ⁅eb, u⁆ eb = ρ * g u ⁅e, eb⁆ := by linarith [eq0, hx2]
    have hsum0 : g ⁅e, u⁆ eb + g ⁅eb, u⁆ e = 0 := by rw [hdiff, hx2, hy1, sub_self, mul_zero]
    have hx1 : g ⁅e, u⁆ eb = om * g u ⁅e, eb⁆ := by
      linear_combination -(1 / 4 : ℝ) * eq1 + ρ * hx2 + (1 / 4 : ℝ) * hsum0 -
        (1 / 4 : ℝ) * g u ⁅e, eb⁆ * hom4
    exact ⟨hx1, hx2, hy1, by linarith [hsum0, hx1]⟩
  let A : H_sub →ₗ[ℝ] H_sub :=
    { toFun := fun u ↦ ⟨⁅e, (u : L)⁆ - g ⁅e, (u : L)⁆ eb • e - g ⁅e, (u : L)⁆ e • eb, hsubH _⟩
      map_add' := fun u v ↦ by ext; simp [lie_add, add_smul]; abel
      map_smul' := fun r u ↦ by ext; simp [lie_smul, smul_sub, mul_smul] }
  let B : H_sub →ₗ[ℝ] H_sub :=
    { toFun := fun u ↦ ⟨⁅eb, (u : L)⁆ - g ⁅eb, (u : L)⁆ eb • e - g ⁅eb, (u : L)⁆ e • eb, hsubH _⟩
      map_add' := fun u v ↦ by ext; simp [lie_add, add_smul]; abel
      map_smul' := fun r u ↦ by ext; simp [lie_smul, smul_sub, mul_smul] }
  have hAe : ∀ u : H_sub, ⁅e, (u : L)⁆ = (om * g u ⁅e, eb⁆) • e + (ρ * g u ⁅e, eb⁆) • eb + A u := by
    intro u; obtain ⟨h1, h2, -, -⟩ := hcoeff u u.2
    change ⁅e, (u : L)⁆ = (om * g u ⁅e, eb⁆) • e + (ρ * g u ⁅e, eb⁆) • eb +
      (⁅e, (u : L)⁆ - g ⁅e, (u : L)⁆ eb • e - g ⁅e, (u : L)⁆ e • eb)
    rw [h1, h2]; abel
  have hBeb : ∀ u : H_sub, ⁅eb, (u : L)⁆ =
      (ρ * g u ⁅e, eb⁆) • e - (om * g u ⁅e, eb⁆) • eb + B u := by
    intro u; obtain ⟨-, -, h3, h4⟩ := hcoeff u u.2
    change ⁅eb, (u : L)⁆ = (ρ * g u ⁅e, eb⁆) • e - (om * g u ⁅e, eb⁆) • eb +
      (⁅eb, (u : L)⁆ - g ⁅eb, (u : L)⁆ eb • e - g ⁅eb, (u : L)⁆ e • eb)
    rw [h3, h4]; module
  have hskew : IsGSkewAdjoint (subalgebraBilin g H_sub) A ∧
      IsGSkewAdjoint (subalgebraBilin g H_sub) B := by
    have hpair : ∀ u v : H_sub, g (A u) v = -g u (A v) ∧ g (B u) v = -g u (B v) := by
      intro u v
      have c1 := hC u e v; have c2 := hC u eb v
      rw [codazziBracketEq_def, hFH u u.2, hFH v v.2, hFe] at c1
      rw [codazziBracketEq_def, hFH u u.2, hFH v v.2, hFeb] at c2
      obtain ⟨huve, huveb⟩ := (hmemH ⁅(u : L), (v : L)⁆).mp (hH_lie u u.2 v v.2)
      obtain ⟨hve, hveb⟩ := horth v v.2; obtain ⟨hue, hueb⟩ := horth u u.2
      have hgeu_v : g ⁅e, (u : L)⁆ v = g (A u) v := by
        rw [hAe u]; simp [hg.symm.eq e v, hg.symm.eq eb v, hve, hveb]
      have hgev_u : g ⁅e, (v : L)⁆ u = g u (A v) := by
        rw [hAe v]; simp [hg.symm.eq e u, hg.symm.eq eb u, hue, hueb, hg.symm.eq (A v : L) u]
      have hgbu_v : g ⁅eb, (u : L)⁆ v = g (B u) v := by
        rw [hBeb u]; simp [hg.symm.eq e v, hg.symm.eq eb v, hve, hveb]
      have hgbv_u : g ⁅eb, (v : L)⁆ u = g u (B v) := by
        rw [hBeb v]; simp [hg.symm.eq e u, hg.symm.eq eb u, hue, hueb, hg.symm.eq (B v : L) u]
      have hsku1 : ⁅(u : L), e⁆ = -⁅e, (u : L)⁆ := (lie_skew (u : L) e).symm
      have hsku2 : ⁅(u : L), eb⁆ = -⁅eb, (u : L)⁆ := (lie_skew (u : L) eb).symm
      simp only [smul_lie, lie_smul, lie_sub, lie_add, sub_lie, add_lie, hsku1, hsku2,
        map_neg, map_sub, map_add, map_smul, LinearMap.neg_apply, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, huve, huveb,
        hgeu_v, hgev_u, hgbu_v, hgbv_u] at c1 c2
      have ha1 : (a - α) * (g (A u) v + g u (A v)) = b * (g (B u) v + g u (B v)) := by linarith
      have ha2 : (a - α) * (g (B u) v + g u (B v)) = -b * (g (A u) v + g u (A v)) := by linarith
      have hpos : 0 < (a - α) ^ 2 + b ^ 2 := by positivity
      have hA0 : g (A u) v + g u (A v) = 0 :=
        (mul_eq_zero.mp (by linear_combination (a - α) * ha1 + b * ha2 :
          ((a - α) ^ 2 + b ^ 2) * (g (A u) v + g u (A v)) = 0)).resolve_left hpos.ne'
      have hB0 : g (B u) v + g u (B v) = 0 := by
        rw [hA0, mul_zero] at ha1
        exact (mul_eq_zero.mp ha1.symm).resolve_left hb
      exact ⟨by linarith, by linarith⟩
    exact ⟨fun u v ↦ by simpa [subalgebraBilin_apply] using (hpair u v).1,
      fun u v ↦ by simpa [subalgebraBilin_apply] using (hpair u v).2⟩
  exact ⟨hH_lie, hu0H, H_sub, A, B, rfl, hskew.1, hskew.2, hAe, hBeb⟩

private theorem witt_orthonormal_trace_split {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) (H : LieSubalgebra ℝ L)
    (hEuc : IsEuclideanBilin (subalgebraBilin g H))
    {e eb : L} (htop : H.toSubmodule ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u ∈ H, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ H)) ℝ H,
      (∀ i j, g (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ u v : H, ∑ i, g (b i) u * g (b i) v = g u v) ∧
      (∀ S : H →ₗ[ℝ] H, LinearMap.trace ℝ H S = ∑ i, g (S (b i)) (b i)) ∧
      (∀ T : L →ₗ[ℝ] L, LinearMap.trace ℝ L T =
        (∑ i, g (T (b i)) (b i)) + g (T eb) e + g (T e) eb) := by
  obtain ⟨b, hb⟩ := hEuc.exists_orthonormal_basis
  have hebe : g eb e = 1 := (hg.symm.eq eb e).trans heeb
  have hbi : ∀ i j, g (b i) (b j) = if i = j then 1 else 0 := fun i j ↦ by
    simpa [subalgebraBilin_apply] using hb i j
  have hdualH : (subalgebraBilin g H).dualBasis hEuc.nondegenerate b = b :=
    DFunLike.coe_injective <|
      (LinearMap.BilinForm.dualBasis_eq_iff hEuc.nondegenerate b b).mpr fun i j ↦ by
        simp [subalgebraBilin_apply, hbi i j, eq_comm]
  have hparseval : ∀ u v : H, ∑ i, g (b i) u * g (b i) v = g u v := by
    intro u v
    have hu : u = ∑ i, g (b i) u • b i := by
      conv_lhs => rw [← b.sum_repr u]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hr := LinearMap.BilinForm.dualBasis_repr_apply hEuc.nondegenerate b u i
      rw [hdualH] at hr; rw [hr]; simp [subalgebraBilin_apply, hg.symm.eq]
    have hval : g u v = subalgebraBilin g H u v := (subalgebraBilin_apply g H u v).symm
    rw [hval]; conv_rhs => rw [hu]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      subalgebraBilin_apply]
  have htrH : ∀ S : H →ₗ[ℝ] H, LinearMap.trace ℝ H S = ∑ i, g (S (b i)) (b i) := fun S ↦ by
    rw [← LinearMap.BilinForm.metricTrace_compLeft (subalgebraBilin g H) hEuc.nondegenerate S,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (subalgebraBilin g H) hEuc.nondegenerate _ b,
      hdualH]
    simp only [LinearMap.BilinForm.compLeft_apply, subalgebraBilin_apply]
  let fam : Fin (Module.finrank ℝ H) ⊕ Fin 2 → L := Sum.elim (fun i ↦ (b i : L)) ![e, eb]
  have hli : LinearIndependent ℝ fam := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hc
    simp only [fam, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hci : ∀ i, c (Sum.inl i) = 0 := fun i ↦ by
      have h := congrArg (fun z ↦ g z (b i)) hc
      simp only [map_add, map_sum, map_smul, map_zero, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, hbi,
        hg.symm.eq e (b i), hg.symm.eq eb (b i), (horth (b i) (b i).2).1,
        (horth (b i) (b i).2).2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, add_zero] at h
      exact h
    have hc0 : c (Sum.inr 0) = 0 := by
      have h := congrArg (fun z ↦ g z eb) hc
      simp only [map_add, map_sum, map_smul, map_zero, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
        fun i ↦ (horth (b i) (b i).2).2, heeb, heb, mul_zero, Finset.sum_const_zero,
        zero_add, add_zero, mul_one] at h
      exact h
    have hc1 : c (Sum.inr 1) = 0 := by
      have h := congrArg (fun z ↦ g z e) hc
      simp only [map_add, map_sum, map_smul, map_zero, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
        fun i ↦ (horth (b i) (b i).2).1, hee, hebe, mul_zero, Finset.sum_const_zero,
        zero_add, mul_one] at h
      exact h
    rintro (i | j); · exact hci i
    · fin_cases j <;> assumption
  have hsp : Submodule.span ℝ (Set.range fam) = ⊤ := by
    have hrng : Set.range fam = Set.range (fun i ↦ (b i : L)) ∪ {e, eb} := by
      ext x; constructor
      · rintro ⟨i | j, rfl⟩; · exact Or.inl ⟨i, rfl⟩
        · fin_cases j <;> simp [fam]
      · rintro (⟨i, rfl⟩ | rfl | rfl)
        exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr 0, rfl⟩, ⟨Sum.inr 1, rfl⟩]
    rw [hrng, Submodule.span_union]
    have hHsp : Submodule.span ℝ (Set.range (fun i ↦ (b i : L))) = H.toSubmodule := by
      rw [show (fun i ↦ (b i : L)) = H.toSubmodule.subtype ∘ b from rfl, Set.range_comp,
        ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [hHsp, htop]
  let B : Module.Basis (Fin (Module.finrank ℝ H) ⊕ Fin 2) ℝ L := Module.Basis.mk hli hsp.ge
  let d : Fin (Module.finrank ℝ H) ⊕ Fin 2 → L := Sum.elim (fun i ↦ (b i : L)) ![eb, e]
  have hdualB : ⇑(g.dualBasis hg.nondegenerate B) = d := by
    refine (LinearMap.BilinForm.dualBasis_eq_iff hg.nondegenerate B d).mpr fun p q ↦ ?_
    simp only [B, Module.Basis.mk_apply, fam, d]
    rcases p with i | j <;> rcases q with k | l
    · simp only [Sum.elim_inl, hbi i k, Sum.inl.injEq, eq_comm]
    · fin_cases l <;> simp [(horth (b i) (b i).2).1, (horth (b i) (b i).2).2]
    · fin_cases j <;> simp [hg.symm.eq e (b k), hg.symm.eq eb (b k),
        (horth (b k) (b k).2).1, (horth (b k) (b k).2).2]
    · fin_cases j <;> fin_cases l <;> simp [hee, heb, heeb, hebe]
  refine ⟨b, hbi, hparseval, htrH, fun T ↦ ?_⟩
  rw [← LinearMap.BilinForm.metricTrace_compLeft g hg.nondegenerate T,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis g hg.nondegenerate _ B]
  simp only [LinearMap.BilinForm.compLeft_apply, hdualB, Fintype.sum_sum_type, Fin.sum_univ_two,
    B, Module.Basis.mk_apply, fam, d, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_assoc]

/-- Proposition L1280 (`main.tex:1280-1313`): under the single-eigenspace `{n-2, z\bar{z}}`
Codazzi bracket relations `\eqref{brzz}`,
`ric(e, e) = -μ * ρ * (1 + 2 * om) + ρ * tr(ad_{u₀}^H)`. -/
theorem ricciBilin_zz_self_e {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H : LieSubalgebra ℝ L) (hEuc : IsEuclideanBilin (subalgebraBilin g H))
    {e eb : L} {u₀ : H} {om ρ : ℝ} {A B : H →ₗ[ℝ] H}
    (htop : H.toSubmodule ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u ∈ H, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1)
    (hA : IsGSkewAdjoint (subalgebraBilin g H) A)
    (hB : IsGSkewAdjoint (subalgebraBilin g H) B)
    (heeb_lie : ⁅e, eb⁆ = (u₀ : L))
    (heu : ∀ u : H, ⁅e, (u : L)⁆ = (om * g u u₀) • e + (ρ * g u u₀) • eb + (A u : L))
    (hebu : ∀ u : H, ⁅eb, (u : L)⁆ = (ρ * g u u₀) • e - (om * g u u₀) • eb + (B u : L)) :
    ricciBilin g hg.nondegenerate e e =
      -(g u₀ u₀) * ρ * (1 + 2 * om) +
        ρ * LinearMap.trace ℝ H (LieAlgebra.ad ℝ H u₀ : H →ₗ[ℝ] H) := by
  have hebe : g eb e = 1 := (hg.symm.eq eb e).trans heeb
  have hgeH : ∀ u : H, g e u = 0 := fun u ↦ (hg.symm.eq e u).trans (horth u u.2).1
  have hgebH : ∀ u : H, g eb u = 0 := fun u ↦ (hg.symm.eq eb u).trans (horth u u.2).2
  have hHge : ∀ u : H, g u e = 0 := fun u ↦ (horth u u.2).1
  have hHgeb : ∀ u : H, g u eb = 0 := fun u ↦ (horth u u.2).2
  have hAself : ∀ u : H, g (A u) u = 0 := fun u ↦ by
    have h := hA u u; simp only [subalgebraBilin_apply, hg.symm.eq u (A u)] at h; linarith
  have hBself : ∀ u : H, g (B u) u = 0 := fun u ↦ by
    have h := hB u u; simp only [subalgebraBilin_apply, hg.symm.eq u (B u)] at h; linarith
  obtain ⟨b, hbi, hparseval, htrH, htrL⟩ :=
    witt_orthonormal_trace_split hg H hEuc htop horth hee heb heeb
  have hmu_sum : ∑ i, g (b i) u₀ * g (b i) u₀ = g u₀ u₀ := hparseval u₀ u₀
  have htr_e : LinearMap.trace ℝ L (LieAlgebra.ad ℝ L e : L →ₗ[ℝ] L) = 0 := by
    rw [htrL]; simp only [LieAlgebra.ad_apply, lie_self, heeb_lie, heu, map_add, map_smul,
      map_zero, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
      hgeH, hgebH, hHge, hAself, mul_zero, add_zero, Finset.sum_const_zero]
  have htr_eb : LinearMap.trace ℝ L (LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L) = 0 := by
    have hsk : ⁅eb, e⁆ = -(u₀ : L) := (lie_skew eb e).symm.trans (congrArg Neg.neg heeb_lie)
    rw [htrL]
    simp only [LieAlgebra.ad_apply, lie_self, hsk, hebu, map_neg, map_add, map_sub, map_smul,
      map_zero, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, hgeH, hgebH, hHgeb, hBself, mul_zero, sub_self, add_zero,
      neg_zero, Finset.sum_const_zero]
  have htr_u : ∀ u : H, LinearMap.trace ℝ L (LieAlgebra.ad ℝ L (u : L) : L →ₗ[ℝ] L) =
      LinearMap.trace ℝ H (LieAlgebra.ad ℝ H u : H →ₗ[ℝ] H) := by
    intro u; rw [htrL, htrH]
    have h1 : g ⁅(u : L), eb⁆ e = om * g u u₀ := by
      rw [(lie_skew (u : L) eb).symm, hebu u]
      simp only [map_neg, map_add, map_sub, map_smul, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hee, hebe, hHge]; ring
    have h2 : g ⁅(u : L), e⁆ eb = -(om * g u u₀) := by
      rw [(lie_skew (u : L) e).symm, heu u]
      simp only [map_neg, map_add, map_smul, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, heb, heeb, hHgeb]; ring
    simp only [LieAlgebra.ad_apply, h1, h2]
    have hsum : ∑ i, g ⁅(u : L), (b i : L)⁆ (b i) = ∑ i, g ((⁅u, b i⁆ : H) : L) (b i) := rfl
    rw [hsum]; ring
  have hHmce : g (meanCurvVec g hg.nondegenerate) e = 0 := by rw [apply_meanCurvVec, htr_e]
  have hHmceb : g (meanCurvVec g hg.nondegenerate) eb = 0 := by rw [apply_meanCurvVec, htr_eb]
  have hHmc_mem : meanCurvVec g hg.nondegenerate ∈ H := by
    obtain ⟨u, hu, w, hw, heq⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top :
      meanCurvVec g hg.nondegenerate ∈ _)
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hw
    have h1 := congrArg (fun z ↦ g z eb) heq; have h2 := congrArg (fun z ↦ g z e) heq
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      (horth u hu).1, (horth u hu).2, hee, heb, heeb, hebe, hHmce, hHmceb] at h1 h2
    have hc0 : c = 0 := by linarith
    have hd0 : d = 0 := by linarith
    rw [← heq, hc0, hd0]; simpa using hu
  let Hmc : H := ⟨meanCurvVec g hg.nondegenerate, hHmc_mem⟩
  have hHmc_e : g ⁅meanCurvVec g hg.nondegenerate, e⁆ e =
      -ρ * LinearMap.trace ℝ H (LieAlgebra.ad ℝ H u₀ : H →ₗ[ℝ] H) := by
    have hval : g (Hmc : L) u₀ = LinearMap.trace ℝ H (LieAlgebra.ad ℝ H u₀ : H →ₗ[ℝ] H) :=
      (apply_meanCurvVec g hg.nondegenerate u₀).trans (htr_u u₀)
    change g ⁅(Hmc : L), e⁆ e = _
    rw [(lie_skew (Hmc : L) e).symm, heu Hmc]
    simp only [map_neg, map_add, map_smul, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hee, hebe, hHge, hval]
    ring
  have htr1 : LinearMap.trace ℝ L ((LieAlgebra.ad ℝ L e : L →ₗ[ℝ] L).comp
      (LieAlgebra.ad ℝ L e : L →ₗ[ℝ] L)) =
      2 * ρ * g u₀ u₀ + LinearMap.trace ℝ H (A.comp A) := by
    rw [htrL, htrH]
    have hterm : ∀ i, g ⁅e, ⁅e, (b i : L)⁆⁆ (b i) =
        ρ * (g (b i) u₀ * g (b i) u₀) + g (A (A (b i))) (b i) := fun i ↦ by
      rw [heu (b i), lie_add, lie_add, lie_smul, lie_smul, lie_self, heeb_lie, heu (A (b i))]
      simp only [smul_zero, zero_add, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hgeH, hgebH, hg.symm.eq (u₀ : L) (b i)]; ring
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, lie_self, map_zero, heeb_lie, heu u₀,
      hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hmu_sum, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hee, hebe, hHge,
      LinearMap.zero_apply]
    ring
  have htr2 : LinearMap.trace ℝ L
      ((gAdjoint g hg.nondegenerate (LieAlgebra.ad ℝ L e : L →ₗ[ℝ] L)).comp
        (LieAlgebra.ad ℝ L e : L →ₗ[ℝ] L)) =
      2 * om * ρ * g u₀ u₀ - LinearMap.trace ℝ H (A.comp A) := by
    rw [htrL, htrH]
    have hterm : ∀ i, g ⁅e, (b i : L)⁆ ⁅e, (b i : L)⁆ =
        2 * om * ρ * (g (b i) u₀ * g (b i) u₀) - g (A (A (b i))) (b i) := fun i ↦ by
      have hAA : g (A (b i)) (A (b i)) = -g (A (A (b i))) (b i) := by
        have h := hA (A (b i)) (b i)
        simp only [subalgebraBilin_apply] at h; rw [hg.symm.eq (A (b i) : L)] at h; linarith
      rw [heu (b i)]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hee, heb, heeb, hebe, hgeH, hgebH, hHge, hHgeb, hAA]; ring
    simp only [LinearMap.comp_apply, apply_gAdjoint, LieAlgebra.ad_apply, lie_self, map_zero,
      LinearMap.zero_apply, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hmu_sum]
    ring
  have hJe_e : adJ g hg.nondegenerate e e = ρ • (u₀ : L) := by
    refine sub_eq_zero.mp (hg.nondegenerate.1 _ fun z ↦ ?_)
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : z ∈ _)
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hw
    let u' : H := ⟨u, hu⟩
    have hu' : u = (u' : L) := rfl
    rw [hu', map_sub, LinearMap.sub_apply, apply_adJ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp only [map_add, map_smul, lie_add, lie_smul, lie_self, heeb_lie, heu u',
      smul_eq_mul, hee, heeb, hgeH, hHge, hHgeb, hg.symm.eq (u₀ : L) u', map_zero]
    ring
  have hJe_eb : adJ g hg.nondegenerate e eb = (-om) • (u₀ : L) := by
    refine sub_eq_zero.mp (hg.nondegenerate.1 _ fun z ↦ ?_)
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : z ∈ _)
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hw
    let u' : H := ⟨u, hu⟩
    have hu' : u = (u' : L) := rfl
    rw [hu', map_sub, LinearMap.sub_apply, apply_adJ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hsk : ⁅eb, e⁆ = -(u₀ : L) := (lie_skew eb e).symm.trans (congrArg Neg.neg heeb_lie)
    simp only [map_add, map_sub, map_smul, lie_add, lie_smul, lie_self, hsk, hebu u', map_neg,
      smul_eq_mul, hee, heeb, hgeH, hHge, hHgeb, hg.symm.eq (u₀ : L) u', map_zero]
    ring
  have hJe_u : ∀ u : H, adJ g hg.nondegenerate e (u : L) =
      (om * g u u₀) • e - (ρ * g u u₀) • eb := by
    intro u; refine sub_eq_zero.mp (hg.nondegenerate.1 _ fun z ↦ ?_)
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : z ∈ _)
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hw
    let v' : H := ⟨v, hv⟩
    have hv' : v = (v' : L) := rfl
    have huv : g e ⁅(u : L), (v' : L)⁆ = 0 := hgeH ⁅u, v'⁆
    have hsk1 : ⁅(u : L), e⁆ = -⁅e, (u : L)⁆ := (lie_skew (u : L) e).symm
    have hsk2 : ⁅(u : L), eb⁆ = -⁅eb, (u : L)⁆ := (lie_skew (u : L) eb).symm
    rw [hv', map_sub, LinearMap.sub_apply, apply_adJ]
    simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      lie_add, lie_smul, hsk1, hsk2, heu u, hebu u, huv, map_neg, smul_eq_mul,
      hee, heb, heeb, hebe, hgeH, hgebH]
    ring
  have htr3 : LinearMap.trace ℝ L ((adJ g hg.nondegenerate e).comp (adJ g hg.nondegenerate e)) =
      4 * om * ρ * g u₀ u₀ := by
    rw [htrL]
    have hsk := isGSkewAdjoint_adJ hg.symm hg.nondegenerate e
    have ht_i : ∀ i, g (adJ g hg.nondegenerate e (adJ g hg.nondegenerate e (b i))) (b i) =
        2 * om * ρ * (g (b i) u₀ * g (b i) u₀) := fun i ↦ by
      rw [hsk (adJ g hg.nondegenerate e (b i)) (b i), hJe_u (b i)]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hee, heb, heeb, hebe]; ring
    have ht_eb : g (adJ g hg.nondegenerate e (adJ g hg.nondegenerate e eb)) e =
        om * ρ * g u₀ u₀ := by
      rw [hsk (adJ g hg.nondegenerate e eb) e, hJe_eb, hJe_e]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    have ht_e : g (adJ g hg.nondegenerate e (adJ g hg.nondegenerate e e)) eb =
        om * ρ * g u₀ u₀ := by
      rw [hsk (adJ g hg.nondegenerate e e) eb, hJe_e, hJe_eb]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    simp only [LinearMap.comp_apply, ht_i, ht_eb, ht_e, ← Finset.mul_sum, hmu_sum]; ring
  rw [ricciBilin_eq_trace_formula hg.symm hg.nondegenerate e e, htr1, htr2, htr3, hHmc_e]; ring

/-- Corollary of Proposition L1280: when `ricciOp e = a • e - b • eb` with `b ≠ 0`, `u₀ = ⁅e, eb⁆`
is nonzero (and hence `0 < g u₀ u₀`). -/
theorem zz_u0_ne_zero {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H : LieSubalgebra ℝ L) (hEuc : IsEuclideanBilin (subalgebraBilin g H))
    {e eb : L} {u₀ : H} {a b om ρ : ℝ} {A B : H →ₗ[ℝ] H}
    (hb : b ≠ 0) (htop : H.toSubmodule ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u ∈ H, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1)
    (hRic_e : ricciOp g hg.nondegenerate e = a • e - b • eb)
    (hA : IsGSkewAdjoint (subalgebraBilin g H) A)
    (hB : IsGSkewAdjoint (subalgebraBilin g H) B)
    (heeb_lie : ⁅e, eb⁆ = (u₀ : L))
    (heu : ∀ u : H, ⁅e, (u : L)⁆ = (om * g u u₀) • e + (ρ * g u u₀) • eb + (A u : L))
    (hebu : ∀ u : H, ⁅eb, (u : L)⁆ = (ρ * g u u₀) • e - (om * g u u₀) • eb + (B u : L)) :
    u₀ ≠ 0 := by
  intro hu0
  have hric := ricciBilin_zz_self_e hg H hEuc htop horth hee heb heeb hA hB heeb_lie heu hebu
  have h1 : ricciBilin g hg.nondegenerate e e = -b := by
    rw [← apply_ricciOp, hRic_e, map_sub, map_smul, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      hee, (hg.symm.eq eb e).trans heeb]; ring
  rw [h1, hu0] at hric
  simp only [ZeroMemClass.coe_zero, map_zero, neg_zero, zero_mul, zero_add] at hric
  exact hb (by linarith)

/-- Proposition `\ref{jacobizz}` (`main.tex:1320-1368`): under `\eqref{brzz}` with `u₀ ≠ 0` and
`(om, ρ) ≠ (0, 0)`, the Jacobi identity forces `u₀ ∈ [H, H]⊥`, `A = 0`, `B = 0`, and
`∀ u : H, ⁅u₀, u⁆ = 0`. -/
theorem jacobi_zz_vanishing {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H : LieSubalgebra ℝ L) (hEuc : IsEuclideanBilin (subalgebraBilin g H))
    {e eb : L} {u₀ : H} {om ρ : ℝ} {A B : H →ₗ[ℝ] H}
    (hu0 : u₀ ≠ 0) (homρ : om ≠ 0 ∨ ρ ≠ 0)
    (horth : ∀ u ∈ H, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1)
    (hA : IsGSkewAdjoint (subalgebraBilin g H) A)
    (hB : IsGSkewAdjoint (subalgebraBilin g H) B)
    (heeb_lie : ⁅e, eb⁆ = (u₀ : L))
    (heu : ∀ u : H, ⁅e, (u : L)⁆ = (om * g u u₀) • e + (ρ * g u u₀) • eb + (A u : L))
    (hebu : ∀ u : H, ⁅eb, (u : L)⁆ = (ρ * g u u₀) • e - (om * g u u₀) • eb + (B u : L)) :
    (∀ u v : H, g ((⁅u, v⁆ : H) : L) u₀ = 0) ∧ A = 0 ∧ B = 0 ∧ ∀ u : H, ⁅u₀, u⁆ = 0 := by
  have hebe : g eb e = 1 := (hg.symm.eq eb e).trans heeb
  have hHge : ∀ u : H, g u e = 0 := fun u ↦ (horth u u.2).1
  have hHgeb : ∀ u : H, g u eb = 0 := fun u ↦ (horth u u.2).2
  have homρ_pos : 0 < om ^ 2 + ρ ^ 2 := by rcases homρ with h | h <;> positivity
  have hjac1 : ∀ u : H,
      ((⁅u, u₀⁆ : H) : L) = (ρ * g (A u) u₀ - om * g (B u) u₀) • e -
        (om * g (A u) u₀ + ρ * g (B u) u₀) • eb + ((B (A u) - A (B u) : H) : L) := by
    intro u
    have hj := lie_jacobi (u : L) e eb
    have h1 : ((⁅u, u₀⁆ : H) : L) = ⁅⁅(u : L), e⁆, eb⁆ + ⁅e, ⁅(u : L), eb⁆⁆ := by
      have h2 : ((⁅u, u₀⁆ : H) : L) = ⁅(u : L), ⁅e, eb⁆⁆ := by rw [heeb_lie]; rfl
      rw [h2, ← sub_eq_zero]
      have h3 : ⁅e, ⁅eb, (u : L)⁆⁆ = -⁅e, ⁅(u : L), eb⁆⁆ := by
        rw [(lie_skew eb (u : L)).symm, lie_neg]
      have h4 : ⁅eb, ⁅(u : L), e⁆⁆ = -⁅⁅(u : L), e⁆, eb⁆ := (lie_skew eb ⁅(u : L), e⁆).symm
      rw [h3, h4] at hj; rw [← hj]; abel
    have hsk1 : ⁅(u : L), e⁆ = -⁅e, (u : L)⁆ := (lie_skew (u : L) e).symm
    have hsk2 : ⁅(u : L), eb⁆ = -⁅eb, (u : L)⁆ := (lie_skew (u : L) eb).symm
    have hsk3 : ⁅(A u : L), eb⁆ = -⁅eb, (A u : L)⁆ := (lie_skew (A u : L) eb).symm
    rw [h1, hsk1, hsk2, heu u, hebu u]
    simp only [neg_lie, lie_neg, add_lie, lie_add, lie_sub, smul_lie, lie_smul, lie_self,
      hsk3, heeb_lie, hebu (A u), heu (B u), AddSubgroupClass.coe_sub]
    module
  have hAu0 : A u₀ = 0 := by
    refine hEuc.nondegenerate.1 (A u₀) fun u ↦ ?_
    have h := hjac1 u
    have h1 := congrArg (fun z ↦ g z eb) h; have h2 := congrArg (fun z ↦ g z e) h
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hee, heb, heeb, hebe, hHge, hHgeb] at h1 h2
    have hAu : g (A u) u₀ = 0 := by
      have h0 : (om ^ 2 + ρ ^ 2) * g (A u) u₀ = 0 := by linear_combination -ρ * h1 + om * h2
      exact (mul_eq_zero.mp h0).resolve_left homρ_pos.ne'
    have hsk := hA u u₀; simp only [subalgebraBilin_apply] at hsk ⊢
    rw [hg.symm.eq (A u₀ : L) u]; linarith
  have hBu0 : B u₀ = 0 := by
    refine hEuc.nondegenerate.1 (B u₀) fun u ↦ ?_
    have h := hjac1 u
    have h1 := congrArg (fun z ↦ g z eb) h; have h2 := congrArg (fun z ↦ g z e) h
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hee, heb, heeb, hebe, hHge, hHgeb] at h1 h2
    have hBu : g (B u) u₀ = 0 := by
      have h0 : (om ^ 2 + ρ ^ 2) * g (B u) u₀ = 0 := by linear_combination om * h1 + ρ * h2
      exact (mul_eq_zero.mp h0).resolve_left homρ_pos.ne'
    have hsk := hB u u₀; simp only [subalgebraBilin_apply] at hsk ⊢
    rw [hg.symm.eq (B u₀ : L) u]; linarith
  have hAB_eq : ∀ u : H, ⁅u₀, u⁆ = A (B u) - B (A u) := by
    intro u; have h := hjac1 u
    have hAu : g (A u) u₀ = 0 := by
      have hsk := hA u u₀; simp only [subalgebraBilin_apply, hAu0, map_zero, neg_zero] at hsk
      exact hsk
    have hBu : g (B u) u₀ = 0 := by
      have hsk := hB u u₀; simp only [subalgebraBilin_apply, hBu0, map_zero, neg_zero] at hsk
      exact hsk
    rw [hAu, hBu] at h
    simp only [mul_zero, sub_self, add_zero, zero_smul, zero_add] at h
    have h' : ⁅u, u₀⁆ = B (A u) - A (B u) := Subtype.ext h
    rw [(lie_skew u₀ u).symm, h']; abel
  have hjac2 : ∀ u v : H,
      (om * g ((⁅u, v⁆ : H) : L) u₀) • e + (ρ * g ((⁅u, v⁆ : H) : L) u₀) • eb + (A ⁅u, v⁆ : L) =
        ((om * g u u₀) • A v + (ρ * g u u₀) • B v - (om * g v u₀) • A u -
          (ρ * g v u₀) • B u + ⁅A u, v⁆ + ⁅u, A v⁆ : H) := by
    intro u v
    have h1 : ⁅e, ((⁅u, v⁆ : H) : L)⁆ = ⁅⁅e, (u : L)⁆, (v : L)⁆ + ⁅(u : L), ⁅e, (v : L)⁆⁆ := by
      have hj := lie_jacobi e (u : L) (v : L)
      have h2 : ⁅(v : L), ⁅e, (u : L)⁆⁆ = -⁅⁅e, (u : L)⁆, (v : L)⁆ :=
        (lie_skew (v : L) ⁅e, (u : L)⁆).symm
      have h3 : ⁅(v : L), e⁆ = -⁅e, (v : L)⁆ := (lie_skew (v : L) e).symm
      rw [h2, h3, lie_neg] at hj
      have hval : ((⁅u, v⁆ : H) : L) = ⁅(u : L), (v : L)⁆ := rfl
      rw [hval, ← sub_eq_zero, ← hj]; abel
    have hsk1 : ⁅(u : L), e⁆ = -⁅e, (u : L)⁆ := (lie_skew (u : L) e).symm
    have hsk2 : ⁅(u : L), eb⁆ = -⁅eb, (u : L)⁆ := (lie_skew (u : L) eb).symm
    rw [← heu ⁅u, v⁆, h1, heu u, heu v]
    simp only [add_lie, lie_add, smul_lie, lie_smul, hsk1, hsk2,
      heu v, hebu v, heu u, hebu u]
    push_cast; module
  have hjac3 : ∀ u v : H,
      (ρ * g ((⁅u, v⁆ : H) : L) u₀) • e - (om * g ((⁅u, v⁆ : H) : L) u₀) • eb + (B ⁅u, v⁆ : L) =
        ((ρ * g u u₀) • A v - (om * g u u₀) • B v - (ρ * g v u₀) • A u +
          (om * g v u₀) • B u + ⁅B u, v⁆ + ⁅u, B v⁆ : H) := by
    intro u v
    have h1 : ⁅eb, ((⁅u, v⁆ : H) : L)⁆ = ⁅⁅eb, (u : L)⁆, (v : L)⁆ + ⁅(u : L), ⁅eb, (v : L)⁆⁆ := by
      have hj := lie_jacobi eb (u : L) (v : L)
      have h2 : ⁅(v : L), ⁅eb, (u : L)⁆⁆ = -⁅⁅eb, (u : L)⁆, (v : L)⁆ :=
        (lie_skew (v : L) ⁅eb, (u : L)⁆).symm
      have h3 : ⁅(v : L), eb⁆ = -⁅eb, (v : L)⁆ := (lie_skew (v : L) eb).symm
      rw [h2, h3, lie_neg] at hj
      have hval : ((⁅u, v⁆ : H) : L) = ⁅(u : L), (v : L)⁆ := rfl
      rw [hval, ← sub_eq_zero, ← hj]; abel
    have hsk1 : ⁅(u : L), e⁆ = -⁅e, (u : L)⁆ := (lie_skew (u : L) e).symm
    have hsk2 : ⁅(u : L), eb⁆ = -⁅eb, (u : L)⁆ := (lie_skew (u : L) eb).symm
    rw [← hebu ⁅u, v⁆, h1, hebu u, hebu v]
    simp only [add_lie, lie_add, sub_lie, lie_sub, smul_lie, lie_smul, hsk1, hsk2,
      heu v, hebu v, heu u, hebu u]
    push_cast; module
  have hcomm_orth : ∀ u v : H, g ((⁅u, v⁆ : H) : L) u₀ = 0 := by
    intro u v
    have h := hjac2 u v
    have h1 := congrArg (fun z ↦ g z eb) h; have h2 := congrArg (fun z ↦ g z e) h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hee, heb, heeb, hebe, hHge, hHgeb] at h1 h2
    have h0 : (om ^ 2 + ρ ^ 2) * g ((⁅u, v⁆ : H) : L) u₀ = 0 := by
      linear_combination om * h1 + ρ * h2
    exact (mul_eq_zero.mp h0).resolve_left homρ_pos.ne'
  let C : H →ₗ[ℝ] H := (LieAlgebra.ad ℝ H u₀ : H →ₗ[ℝ] H)
  have hAB : A.comp B - B.comp A = C := LinearMap.ext fun u ↦ (hAB_eq u).symm
  have hC : IsGSkewAdjoint (subalgebraBilin g H) C := hAB ▸ hA.comm hB
  have hmu_ne : g u₀ u₀ ≠ 0 := by simpa [subalgebraBilin_apply] using (hEuc.pos hu0).ne'
  have hCA : C.comp A - A.comp C = (-(g u₀ u₀ * om)) • A + (-(g u₀ u₀ * ρ)) • B := by
    refine LinearMap.ext fun v ↦ ?_
    have h := hjac2 u₀ v; rw [hcomm_orth u₀ v] at h
    simp only [mul_zero, zero_smul, zero_add, add_zero, hAu0, hBu0, smul_zero, sub_zero,
      zero_lie] at h
    have h' : A ⁅u₀, v⁆ = (om * g u₀ u₀) • A v + (ρ * g u₀ u₀) • B v + ⁅u₀, A v⁆ :=
      Subtype.ext h
    change ⁅u₀, A v⁆ - A ⁅u₀, v⁆ = (-(g u₀ u₀ * om)) • A v + (-(g u₀ u₀ * ρ)) • B v
    rw [h']; module
  have hCB : C.comp B - B.comp C = (-(g u₀ u₀ * ρ)) • A - (-(g u₀ u₀ * om)) • B := by
    refine LinearMap.ext fun v ↦ ?_
    have h := hjac3 u₀ v; rw [hcomm_orth u₀ v] at h
    simp only [mul_zero, zero_smul, sub_zero, zero_add, add_zero, hAu0, hBu0, smul_zero,
      zero_lie] at h
    have h' : B ⁅u₀, v⁆ = (ρ * g u₀ u₀) • A v - (om * g u₀ u₀) • B v + ⁅u₀, B v⁆ :=
      Subtype.ext h
    change ⁅u₀, B v⁆ - B ⁅u₀, v⁆ = (-(g u₀ u₀ * ρ)) • A v - (-(g u₀ u₀ * om)) • B v
    rw [h']; module
  have hpq : -(g u₀ u₀ * om) ≠ 0 ∨ -(g u₀ u₀ * ρ) ≠ 0 := by
    rcases homρ with h | h
    · exact Or.inl (neg_ne_zero.mpr (mul_ne_zero hmu_ne h))
    · exact Or.inr (neg_ne_zero.mpr (mul_ne_zero hmu_ne h))
  obtain ⟨hA0, hB0, hC0⟩ :=
    eq_zero_of_isGSkewAdjoint_sl2_relations hEuc A B C hA hB hC hpq hAB hCA hCB
  exact ⟨hcomm_orth, hA0, hB0, fun u ↦ by simpa [C] using LinearMap.congr_fun hC0 u⟩

end ZZStructureAndJacobi

/-! ### 4. Proposition L1402 and Theorem `\ref{mainbiszz}` -/

section ClassificationZZ

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

private theorem basis3_of_null_orth {G₀ : Type*} [AddCommGroup G₀] [Module ℝ G₀]
    {g₀ : LinearMap.BilinForm ℝ G₀} (hg₀ : g₀.IsSymm) {e eb f : G₀}
    (hsp : Submodule.span ℝ {e, eb, f} = ⊤)
    (hee : g₀ e e = 0) (heb : g₀ eb eb = 0) (heeb : g₀ e eb = 1)
    (hef : g₀ e f = 0) (hebf : g₀ eb f = 0) (hff_ne : g₀ f f ≠ 0) :
    ∃ B₀ : Module.Basis (Fin 3) ℝ G₀, B₀ 0 = e ∧ B₀ 1 = eb ∧ B₀ 2 = f := by
  have hebe : g₀ eb e = 1 := (hg₀.eq eb e).trans heeb
  have hfe : g₀ f e = 0 := (hg₀.eq f e).trans hef
  have hfeb : g₀ f eb = 0 := (hg₀.eq f eb).trans hebf
  have hli : LinearIndependent ℝ ![e, eb, f] := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun z ↦ g₀ z eb) hc
      simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, smul_eq_mul, heb, heeb, hfeb] at h; linarith
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun z ↦ g₀ z e) hc
      simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, smul_eq_mul, hee, hebe, hfe] at h; linarith
    have hc2 : c 2 = 0 := by
      have h := congrArg (fun z ↦ g₀ z f) hc
      simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, smul_eq_mul, hef, hebf] at h
      exact (mul_eq_zero.mp (by linarith : c 2 * g₀ f f = 0)).resolve_right hff_ne
    intro i; fin_cases i <;> assumption
  have hrng : Set.range ![e, eb, f] = {e, eb, f} := by
    ext x; refine ⟨fun ⟨i, hx⟩ ↦ by fin_cases i <;> simp [← hx], ?_⟩
    rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  exact ⟨Module.Basis.mk hli (by rw [hrng, hsp]), by simp, by simp, by simp⟩

/-- Proposition L1402 (`main.tex:1402-1434`): a 3-dimensional Lorentzian Lie algebra `G₀` with
basis `(e, eb, f)` satisfying `[e, eb] = f`, `[e, f] = (-α/4) • (e + ε √3 eb)`,
`[eb, f] = (-α/4) • (ε √3 e - eb)` (`ε = 1 ∨ ε = -1`, `α < 0`), `g e e = g eb eb = 0`,
`g e f = g eb f = 0`, `g e eb = 1`, and `g f f = -α / 2` is metric-Lie isomorphic to
`(sl(2, ℝ), sl2LorentzBilin α)`. -/
theorem exists_isMetricLieEquiv_sl2_of_zz {G₀ : Type*} [LieRing G₀] [LieAlgebra ℝ G₀]
    [FiniteDimensional ℝ G₀] {g₀ : LinearMap.BilinForm ℝ G₀} (hg₀ : g₀.IsSymm)
    {e eb f : G₀} {α ε : ℝ} (hα : α < 0) (hε : ε = 1 ∨ ε = -1)
    (hsp : Submodule.span ℝ {e, eb, f} = ⊤)
    (hee : g₀ e e = 0) (heb : g₀ eb eb = 0) (heeb : g₀ e eb = 1)
    (hef : g₀ e f = 0) (hebf : g₀ eb f = 0) (hff : g₀ f f = -α / 2)
    (heeb_lie : ⁅e, eb⁆ = f)
    (hef_lie : ⁅e, f⁆ = (-α / 4) • (e + (ε * Real.sqrt 3) • eb))
    (hebf_lie : ⁅eb, f⁆ = (-α / 4) • ((ε * Real.sqrt 3) • e - eb)) :
    ∃ φ : G₀ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
      IsMetricLieEquiv g₀ (sl2LorentzBilin α) φ := by
  have hα0 : α ≠ 0 := hα.ne
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hebe : g₀ eb e = 1 := (hg₀.eq eb e).trans heeb
  have hfe : g₀ f e = 0 := (hg₀.eq f e).trans hef
  have hfeb : g₀ f eb = 0 := (hg₀.eq f eb).trans hebf
  obtain ⟨B₀, -, -, -⟩ := basis3_of_null_orth hg₀ hsp hee heb heeb hef hebf (by linarith)
  have l21 : ⁅sl2X2, sl2X1⁆ = (-2 : ℝ) • sl2X3 := by rw [← lie_skew, lie_sl2X1_sl2X2, neg_smul]
  have l13 : ⁅sl2X1, sl2X3⁆ = (-2 : ℝ) • sl2X2 := by rw [← lie_skew, lie_sl2X3_sl2X1, neg_smul]
  have l23 : ⁅sl2X2, sl2X3⁆ = (-2 : ℝ) • sl2X1 := by rw [← lie_skew, lie_sl2X3_sl2X2, neg_smul]
  have hmkEquiv : ∀ (f1 f2 f3 : G₀),
      ⁅f1, f2⁆ = (2 : ℝ) • f3 → ⁅f3, f1⁆ = (2 : ℝ) • f2 → ⁅f3, f2⁆ = (2 : ℝ) • f1 →
      g₀ f1 f1 = -8 / α → g₀ f1 f2 = 0 → g₀ f1 f3 = 8 / α →
      g₀ f2 f2 = -8 / α → g₀ f2 f3 = 0 → g₀ f3 f3 = 0 →
      ∃ φ : G₀ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
        IsMetricLieEquiv g₀ (sl2LorentzBilin α) φ := by
    intro f1 f2 f3 hb12 hb31 hb32 hg11 hg12 hg13 hg22 hg23 hg33
    have hg21 : g₀ f2 f1 = 0 := (hg₀.eq f2 f1).trans hg12
    have hg31 : g₀ f3 f1 = 8 / α := (hg₀.eq f3 f1).trans hg13
    have hg32 : g₀ f3 f2 = 0 := (hg₀.eq f3 f2).trans hg23
    let ψ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ[ℝ] G₀ := sl2Basis.constr ℝ ![f1, f2, f3]
    have hψ0 : ψ sl2X1 = f1 := by
      rw [← sl2Basis_zero]; simpa [ψ] using sl2Basis.constr_basis ℝ ![f1, f2, f3] 0
    have hψ1 : ψ sl2X2 = f2 := by
      rw [← sl2Basis_one]; simpa [ψ] using sl2Basis.constr_basis ℝ ![f1, f2, f3] 1
    have hψ2 : ψ sl2X3 = f3 := by
      rw [← sl2Basis_two]; simpa [ψ] using sl2Basis.constr_basis ℝ ![f1, f2, f3] 2
    have hψ_met : ∀ u v, g₀ (ψ u) (ψ v) = sl2LorentzBilin α u v := fun u v ↦ by
      rw [← sl2Basis.sum_repr u, ← sl2Basis.sum_repr v, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [sl2Basis_zero, sl2Basis_one, sl2Basis_two, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hψ0, hψ1, hψ2,
        hg11, hg12, hg13, hg21, hg22, hg23, hg31, hg32, hg33,
        sl2_g11, sl2_g12, sl2_g13, sl2_g21, sl2_g22, sl2_g23,
        sl2_g31, sl2_g32, sl2_g33]
    have hinj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
      exact (isLorentzianBilin_sl2LorentzBilin hα).nondegenerate.1 u fun v ↦ by
        rw [← hψ_met u v, LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply]
    have hdim : Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) =
        Module.finrank ℝ G₀ := by
      rw [finrank_sl2, Module.finrank_eq_card_basis B₀, Fintype.card_fin]
    have hbij : Function.Bijective ψ :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    have hb21 : ⁅f2, f1⁆ = (-2 : ℝ) • f3 := by rw [← lie_skew, hb12, neg_smul]
    have hb13 : ⁅f1, f3⁆ = (-2 : ℝ) • f2 := by rw [← lie_skew, hb31, neg_smul]
    have hb23 : ⁅f2, f3⁆ = (-2 : ℝ) • f1 := by rw [← lie_skew, hb32, neg_smul]
    have hψ_lie : ∀ u v, ψ ⁅u, v⁆ = ⁅ψ u, ψ v⁆ := fun u v ↦ by
      rw [← sl2Basis.sum_repr u, ← sl2Basis.sum_repr v, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [sl2Basis_zero, sl2Basis_one, sl2Basis_two, add_lie, lie_add, smul_lie,
        lie_smul, map_add, map_neg, map_smul, smul_neg, hψ0, hψ1, hψ2, lie_self, map_zero,
        smul_zero, lie_sl2X1_sl2X2, lie_sl2X3_sl2X1, lie_sl2X3_sl2X2, l21, l13, l23,
        hb12, hb31, hb32, hb21, hb13, hb23, neg_smul, smul_smul]
    let ψLie : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ G₀ :=
      { ψ with map_lie' := fun {u v} ↦ hψ_lie u v }
    let ev : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ G₀ := LieEquiv.ofBijective ψLie hbij
    exact ⟨ev.symm, ((isMetricLieEquiv_iff _ _ _).mpr hψ_met).symm⟩
  have hebe_lie : ⁅eb, e⁆ = -f := (lie_skew eb e).symm.trans (congrArg Neg.neg heeb_lie)
  rcases hε with rfl | rfl
  · have hbpos : 0 < -4 * Real.sqrt 3 / α := div_pos_of_neg_of_neg (by nlinarith) hα
    let b : ℝ := Real.sqrt (-4 * Real.sqrt 3 / α)
    have hbsq : b ^ 2 = -4 * Real.sqrt 3 / α := Real.sq_sqrt hbpos.le
    let f1 : G₀ := (Real.sqrt 3 * b / 3) • e + b • eb
    let f2 : G₀ := (4 / α) • f
    let f3 : G₀ := (-2 * Real.sqrt 3 * b / 3) • e
    have hα_cancel : 4 / α * (-α / 4) = -1 := by field_simp
    have hf2_e : ⁅e, f2⁆ = -(e + Real.sqrt 3 • eb) := by
      simp only [f2, lie_smul, hef_lie, one_mul, smul_smul, hα_cancel, neg_one_smul]
    have hf2_eb : ⁅eb, f2⁆ = -(Real.sqrt 3 • e - eb) := by
      simp only [f2, lie_smul, hebf_lie, one_mul, smul_smul, hα_cancel, neg_one_smul]
    have hs3_b1 : Real.sqrt 3 * b / 3 * Real.sqrt 3 = b := by
      calc Real.sqrt 3 * b / 3 * Real.sqrt 3 = Real.sqrt 3 ^ 2 * b / 3 := by ring
        _ = b := by rw [hs3_sq]; ring
    have hs3_b2 : -2 * Real.sqrt 3 * b / 3 * Real.sqrt 3 = -2 * b := by
      calc -2 * Real.sqrt 3 * b / 3 * Real.sqrt 3 = -2 * (Real.sqrt 3 ^ 2) * b / 3 := by ring
        _ = -2 * b := by rw [hs3_sq]; ring
    refine hmkEquiv f1 f2 f3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [f1, f3, add_lie, smul_lie, hf2_e, hf2_eb, smul_neg, smul_add, smul_sub,
        smul_smul, hs3_b1]
      module
    · simp only [f1, f2, f3, lie_add, smul_lie, lie_smul, lie_self, heeb_lie, smul_zero,
        zero_add, smul_smul]
      congr 1
      calc b * (-2 * Real.sqrt 3 * b / 3) = -2 * Real.sqrt 3 / 3 * b ^ 2 := by ring
        _ = 2 * (4 / α) := by rw [hbsq]; field_simp; rw [hs3_sq]
    · simp only [f1, f3, smul_lie, hf2_e, smul_neg, smul_add, smul_smul, hs3_b2]
      module
    · simp only [f1, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hee, heb, heeb, hebe]
      calc Real.sqrt 3 * b / 3 * (Real.sqrt 3 * b / 3 * 0 + b * 1) +
            b * (Real.sqrt 3 * b / 3 * 1 + b * 0)
          = 2 * Real.sqrt 3 / 3 * b ^ 2 := by ring
        _ = -8 / α := by rw [hbsq]; field_simp; rw [hs3_sq]; ring
    · simp only [f1, f2, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hef, hebf]; ring
    · simp only [f1, f3, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hee, hebe]
      calc -2 * Real.sqrt 3 * b / 3 * (Real.sqrt 3 * b / 3 * 0 + b * 1)
          = -2 * Real.sqrt 3 / 3 * b ^ 2 := by ring
        _ = 8 / α := by rw [hbsq]; field_simp; rw [hs3_sq]; ring
    · simp only [f2, map_smul, LinearMap.smul_apply, smul_eq_mul, hff]; field_simp; ring
    · simp only [f2, f3, map_smul, LinearMap.smul_apply, smul_eq_mul, hfe]; ring
    · simp only [f3, map_smul, LinearMap.smul_apply, smul_eq_mul, hee]; ring
  · have hbpos : 0 < -16 * Real.sqrt 3 / (3 * α) :=
      div_pos_of_neg_of_neg (by nlinarith) (by linarith)
    let b : ℝ := Real.sqrt (-16 * Real.sqrt 3 / (3 * α))
    have hbsq : b ^ 2 = -16 * Real.sqrt 3 / (3 * α) := Real.sq_sqrt hbpos.le
    let g1 : G₀ := (-Real.sqrt 3 * b / 2) • e - (b / 2) • eb
    let g2 : G₀ := (-4 / α) • f
    let g3 : G₀ := b • eb
    have hα_cancel : -4 / α * (-α / 4) = 1 := by field_simp
    have hg2_e : ⁅e, g2⁆ = e - Real.sqrt 3 • eb := by
      simp only [g2, lie_smul, hef_lie, neg_one_mul, neg_smul, smul_smul, hα_cancel, one_smul,
        sub_eq_add_neg]
    have hg2_eb : ⁅eb, g2⁆ = -(Real.sqrt 3 • e) - eb := by
      simp only [g2, lie_smul, hebf_lie, neg_one_mul, neg_smul, smul_smul, hα_cancel, one_smul]
    have hs3_g1 : -Real.sqrt 3 * b / 2 * Real.sqrt 3 = -3 * b / 2 := by
      calc -Real.sqrt 3 * b / 2 * Real.sqrt 3 = -(Real.sqrt 3 ^ 2) * b / 2 := by ring
        _ = -3 * b / 2 := by rw [hs3_sq]
    refine hmkEquiv g1 g2 g3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [g1, g3, sub_lie, smul_lie, hg2_e, hg2_eb, smul_sub, smul_neg, smul_smul, hs3_g1]
      module
    · simp only [g1, g2, g3, lie_sub, smul_lie, lie_smul, lie_self, hebe_lie, smul_zero,
        sub_zero, smul_neg, smul_smul]
      rw [← neg_smul]
      congr 1
      calc -(-Real.sqrt 3 * b / 2 * b) = Real.sqrt 3 / 2 * b ^ 2 := by ring
        _ = 2 * (-4 / α) := by rw [hbsq]; field_simp; rw [hs3_sq]; ring
    · simp only [g1, g3, smul_lie, hg2_eb, smul_sub, smul_neg, smul_smul]
      module
    · simp only [g1, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hee, heb, heeb, hebe]
      calc -Real.sqrt 3 * b / 2 * (-Real.sqrt 3 * b / 2 * 0 - b / 2 * 1) -
            b / 2 * (-Real.sqrt 3 * b / 2 * 1 - b / 2 * 0)
          = Real.sqrt 3 / 2 * b ^ 2 := by ring
        _ = -8 / α := by rw [hbsq]; field_simp; rw [hs3_sq]; ring
    · simp only [g1, g2, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hef, hebf]; ring
    · simp only [g1, g3, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, heb, heeb]
      calc b * (-Real.sqrt 3 * b / 2 * 1 - b / 2 * 0)
          = -Real.sqrt 3 / 2 * b ^ 2 := by ring
        _ = 8 / α := by rw [hbsq]; field_simp; rw [hs3_sq]; ring
    · simp only [g2, map_smul, LinearMap.smul_apply, smul_eq_mul, hff]; field_simp; ring
    · simp only [g2, g3, map_smul, LinearMap.smul_apply, smul_eq_mul, hfeb]; ring
    · simp only [g3, map_smul, LinearMap.smul_apply, smul_eq_mul, heb]; ring

private theorem ricci_zz_3d_formulas {G₀ : Type*} [LieRing G₀] [LieAlgebra ℝ G₀]
    [FiniteDimensional ℝ G₀] {g₀ : LinearMap.BilinForm ℝ G₀} (hg₀ : IsLorentzianBilin g₀)
    {e eb f : G₀} {om ρ μ : ℝ} (hμ : 0 < μ)
    (hsp : Submodule.span ℝ {e, eb, f} = ⊤)
    (hee : g₀ e e = 0) (heb : g₀ eb eb = 0) (heeb : g₀ e eb = 1)
    (hef : g₀ e f = 0) (hebf : g₀ eb f = 0) (hff : g₀ f f = μ)
    (heeb_lie : ⁅e, eb⁆ = f)
    (hef_lie : ⁅e, f⁆ = (om * μ) • e + (ρ * μ) • eb)
    (hebf_lie : ⁅eb, f⁆ = (ρ * μ) • e - (om * μ) • eb) :
    ricciBilin g₀ hg₀.nondegenerate e e = -μ * ρ * (1 + 2 * om) ∧
    ricciBilin g₀ hg₀.nondegenerate e eb = (om + 1 / 2) * μ ∧
    ricciBilin g₀ hg₀.nondegenerate f f = -μ ^ 2 * (1 / 2 + 2 * ρ ^ 2) := by
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hebe : g₀ eb e = 1 := (hg₀.symm.eq eb e).trans heeb
  have hfe : g₀ f e = 0 := (hg₀.symm.eq f e).trans hef
  have hfeb : g₀ f eb = 0 := (hg₀.symm.eq f eb).trans hebf
  have hebe_lie : ⁅eb, e⁆ = -f := (lie_skew eb e).symm.trans (congrArg Neg.neg heeb_lie)
  have hfe_lie : ⁅f, e⁆ = -⁅e, f⁆ := (lie_skew f e).symm
  have hfeb_lie : ⁅f, eb⁆ = -⁅eb, f⁆ := (lie_skew f eb).symm
  obtain ⟨B₀, hB0, hB1, hB2⟩ := basis3_of_null_orth hg₀.symm hsp hee heb heeb hef hebf
    (hff.trans_ne hμ0)
  have hdual : ⇑(g₀.dualBasis hg₀.nondegenerate B₀) = ![eb, e, (1 / μ) • f] :=
    (LinearMap.BilinForm.dualBasis_eq_iff hg₀.nondegenerate B₀ _).mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [hB0, hB1, hB2, hee, heb, heeb, hebe, hef, hebf, hfe, hfeb, hff, hμ0]
  have hLC :
      leviCivita g₀ hg₀.nondegenerate e e = (-ρ) • f ∧
      leviCivita g₀ hg₀.nondegenerate e eb = (1 / 2 : ℝ) • f ∧
      leviCivita g₀ hg₀.nondegenerate e f = (-μ / 2) • e + (ρ * μ) • eb ∧
      leviCivita g₀ hg₀.nondegenerate eb e = (-1 / 2 : ℝ) • f ∧
      leviCivita g₀ hg₀.nondegenerate eb eb = (-ρ) • f ∧
      leviCivita g₀ hg₀.nondegenerate eb f = (ρ * μ) • e + (μ / 2) • eb ∧
      leviCivita g₀ hg₀.nondegenerate f e = (-(om + 1 / 2) * μ) • e ∧
      leviCivita g₀ hg₀.nondegenerate f eb = ((om + 1 / 2) * μ) • eb ∧
      leviCivita g₀ hg₀.nondegenerate f f = 0 := by
    have hchk : ∀ u v w : G₀,
        2 * g₀ w e = g₀ ⁅u, v⁆ e - g₀ ⁅v, e⁆ u + g₀ ⁅e, u⁆ v →
        2 * g₀ w eb = g₀ ⁅u, v⁆ eb - g₀ ⁅v, eb⁆ u + g₀ ⁅eb, u⁆ v →
        2 * g₀ w f = g₀ ⁅u, v⁆ f - g₀ ⁅v, f⁆ u + g₀ ⁅f, u⁆ v →
        leviCivita g₀ hg₀.nondegenerate u v = w := by
      intro u v w hk0 hk1 hk2; symm
      refine (eq_leviCivita_iff g₀ hg₀.nondegenerate u v w).mpr fun z ↦ ?_
      rw [← B₀.sum_repr z, Fin.sum_univ_three]
      simp only [hB0, hB1, hB2, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, lie_add, add_lie, lie_smul, smul_lie]
      linarith [congrArg (B₀.repr z 0 * ·) hk0, congrArg (B₀.repr z 1 * ·) hk1,
        congrArg (B₀.repr z 2 * ·) hk2]
    refine ⟨hchk _ _ _ ?_ ?_ ?_, hchk _ _ _ ?_ ?_ ?_, hchk _ _ _ ?_ ?_ ?_,
      hchk _ _ _ ?_ ?_ ?_, hchk _ _ _ ?_ ?_ ?_, hchk _ _ _ ?_ ?_ ?_,
      hchk _ _ _ ?_ ?_ ?_, hchk _ _ _ ?_ ?_ ?_, hchk _ _ _ ?_ ?_ ?_⟩ <;>
      simp only [lie_self, heeb_lie, hebe_lie, hef_lie, hebf_lie, hfe_lie, hfeb_lie,
        map_zero, map_neg, map_add, map_sub, map_smul, LinearMap.zero_apply,
        LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hee, heb, heeb, hebe, hef, hebf, hfe, hfeb, hff] <;> ring
  obtain ⟨Lee, Leeb, Lef, Lebe, Lebeb, Lebf, Lfe, Lfeb, Lff⟩ := hLC
  have htr : ∀ u v : G₀, ricciBilin g₀ hg₀.nondegenerate u v =
      g₀ (curvOp g₀ hg₀.nondegenerate u e v) eb +
      g₀ (curvOp g₀ hg₀.nondegenerate u eb v) e +
      (1 / μ) * g₀ (curvOp g₀ hg₀.nondegenerate u f v) f := fun u v ↦ by
    rw [ricciBilin_def,
      ← LinearMap.BilinForm.metricTrace_compLeft g₀ hg₀.nondegenerate
        ((curvOp g₀ hg₀.nondegenerate u).flip v),
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis g₀ hg₀.nondegenerate _ B₀, hdual,
      Fin.sum_univ_three]
    simp only [LinearMap.BilinForm.compLeft_apply, LinearMap.flip_apply, hB0, hB1, hB2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_div, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [htr] <;>
    simp only [curvOp_apply, lie_self, heeb_lie, hef_lie, hebf_lie, hfe_lie, hfeb_lie,
      Lee, Leeb, Lef, Lebe, Lebeb, Lebf, Lfe, Lfeb, Lff,
      map_zero, map_neg, map_add, map_sub, map_smul, LinearMap.zero_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hee, heb, heeb, hebe, hff] <;> field_simp [hμ0] <;> ring

/-- **Theorem `\ref{mainbiszz}`** (`main.tex:1226-1233`): let `(L, g)` be a Lorentzian Lie algebra
of dimension `≥ 3` whose Ricci operator is of type `{n-2, z\bar{z}}` with unique real eigenvalue
`α` (given by `H ⊕ span{e, eb} = ⊤`, `Ric|_H = α id_H`, `Ric e = a e - b eb`,
`Ric eb = b e + a eb`, `b ≠ 0`). Then:
1. `(L, g)` has harmonic curvature if and only if either
   - `dim L = 3`, `α < 0`, and `(L, g)` is metric-Lie isomorphic to
     `(sl(2, ℝ), sl2LorentzBilin α)`, or
   - `dim L > 3`, `α < 0`, and `(L, g)` is metric-Lie isomorphic to the orthogonal product of
     `(sl(2, ℝ), sl2LorentzBilin α)` with a Euclidean `α`-Einstein Lie subalgebra `H₀` of `L`.
2. Whenever `(L, g)` has harmonic curvature, `(L, g)` is **not** Ricci-parallel. -/
theorem hasHarmonicCurvature_zz_singleEigenvalue_iff {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) (hdim : 3 ≤ Module.finrank ℝ L)
    {H : Submodule ℝ L} {e eb : L} {α a b : ℝ} (hb : b ≠ 0)
    (htop : H ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u ∈ H, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1)
    (hRicH : ∀ u ∈ H, ricciOp g hg.nondegenerate u = α • u)
    (hRice : ricciOp g hg.nondegenerate e = a • e - b • eb)
    (hRiceb : ricciOp g hg.nondegenerate eb = b • e + a • eb) :
    (HasHarmonicCurvature g hg.nondegenerate ↔
      (Module.finrank ℝ L = 3 ∧ α < 0 ∧
        ∃ φ : L ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
          IsMetricLieEquiv g (sl2LorentzBilin α) φ) ∨
      (3 < Module.finrank ℝ L ∧ α < 0 ∧
        ∃ (H₀ : LieSubalgebra ℝ L) (hEuc₀ : IsEuclideanBilin (subalgebraBilin g H₀)),
          IsEinsteinLieAlgebra (subalgebraBilin g H₀) hEuc₀.nondegenerate α ∧
          ∃ φ : (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × H₀) ≃ₗ⁅ℝ⁆ L,
            IsMetricLieEquiv (prodBilin (sl2LorentzBilin α) (subalgebraBilin g H₀)) g φ)) ∧
    (HasHarmonicCurvature g hg.nondegenerate → ¬ IsRicciParallel g hg.nondegenerate) := by
  have hiff : HasHarmonicCurvature g hg.nondegenerate ↔
      (Module.finrank ℝ L = 3 ∧ α < 0 ∧
        ∃ φ : L ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
          IsMetricLieEquiv g (sl2LorentzBilin α) φ) ∨
      (3 < Module.finrank ℝ L ∧ α < 0 ∧
        ∃ (H₀ : LieSubalgebra ℝ L) (hEuc₀ : IsEuclideanBilin (subalgebraBilin g H₀)),
          IsEinsteinLieAlgebra (subalgebraBilin g H₀) hEuc₀.nondegenerate α ∧
          ∃ φ : (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × H₀) ≃ₗ⁅ℝ⁆ L,
            IsMetricLieEquiv (prodBilin (sl2LorentzBilin α) (subalgebraBilin g H₀)) g φ) := by
    refine ⟨fun hHarm ↦ ?_, fun hCases ↦ ?_⟩
    · have hCod : IsCodazziOp g hg.nondegenerate (ricciOp g hg.nondegenerate) :=
        (hasHarmonicCurvature_iff g hg.nondegenerate).mp hHarm
      let om := ((a - α) ^ 2 - b ^ 2) / (4 * b ^ 2)
      let ρ := (a - α) / (2 * b)
      obtain ⟨hH_lie, hu0H, H_sub, A, B, hH_eq, hA, hB, hAe, hBeb⟩ :=
        codazzi_zz_single_structure hg hb htop horth hee heb heeb hRicH hRice hRiceb hCod
      have hmem_H : ∀ {x : L}, x ∈ H_sub ↔ x ∈ H := fun {x} ↦ by
        rw [← LieSubalgebra.mem_toSubmodule, hH_eq]
      have hD : IsZZEigenspaceDecomp g (ricciOp g hg.nondegenerate) (fun _ : Unit ↦ H) e eb
          (fun _ : Unit ↦ α) a b :=
        (isZZEigenspaceDecomp_iff _ _ _ _ _ _ _ _).mpr
          ⟨hCod.1, hb, fun _ _ _ ↦ Subsingleton.elim _ _, by simpa using htop,
            fun _ ↦ horth, hee, heb, heeb, fun _ ↦ hRicH, hRice, hRiceb⟩
      have hposH : ∀ u ∈ H_sub, u ≠ 0 → 0 < g u u := fun u hu hne ↦
        hD.pos_of_mem_iSup hg u (by simpa using hmem_H.mp hu) hne
      have hEuc : IsEuclideanBilin (subalgebraBilin g H_sub) :=
        isEuclideanBilin_subalgebraBilin hg.symm H_sub hposH
      let u₀ : H_sub := ⟨⁅e, eb⁆, hmem_H.mpr hu0H⟩
      have heeb_lie : ⁅e, eb⁆ = (u₀ : L) := rfl
      have htop_sub : H_sub.toSubmodule ⊔ Submodule.span ℝ {e, eb} = ⊤ := hH_eq.symm ▸ htop
      have horth_sub : ∀ u ∈ H_sub, g u e = 0 ∧ g u eb = 0 := fun u hu ↦ horth u (hmem_H.mp hu)
      have hu0_ne : u₀ ≠ 0 := zz_u0_ne_zero hg H_sub hEuc hb htop_sub horth_sub hee heb heeb
        hRice hA hB heeb_lie hAe hBeb
      have homρ : om ≠ 0 ∨ ρ ≠ 0 := by
        by_contra hnot
        have hom0 : om = 0 := by tauto
        have hρ0 : ρ = 0 := by tauto
        have haa : a - α = 0 := by
          have h1 : (a - α) / (2 * b) = 0 := hρ0
          rw [div_eq_zero_iff] at h1; exact h1.resolve_right (mul_ne_zero two_ne_zero hb)
        have h2 : ((a - α) ^ 2 - b ^ 2) / (4 * b ^ 2) = 0 := hom0
        rw [haa, div_eq_zero_iff] at h2
        have hb2 : b ^ 2 = 0 := by
          linarith [h2.resolve_right (by positivity : 4 * b ^ 2 ≠ 0)]
        exact hb (sq_eq_zero_iff.mp hb2)
      obtain ⟨hcomm_orth, hA0, hB0, had_u0⟩ :=
        jacobi_zz_vanishing hg H_sub hEuc hu0_ne homρ horth_sub hee heb heeb hA hB
          heeb_lie hAe hBeb
      let μ : ℝ := g (u₀ : L) (u₀ : L)
      have hμ_pos : 0 < μ := hposH u₀ u₀.2 (fun h0 ↦ hu0_ne (Subtype.ext h0))
      have hμ_ne : μ ≠ 0 := hμ_pos.ne'
      have hef_lie : ⁅e, (u₀ : L)⁆ = (om * μ) • e + (ρ * μ) • eb := by
        simpa [hA0, μ, heeb_lie] using hAe u₀
      have hebf_lie : ⁅eb, (u₀ : L)⁆ = (ρ * μ) • e - (om * μ) • eb := by
        simpa [hB0, μ, heeb_lie] using hBeb u₀
      have hebe : g eb e = 1 := (hg.symm.eq eb e).trans heeb
      have hef0 : g e (u₀ : L) = 0 := (hg.symm.eq e (u₀ : L)).trans (horth_sub u₀ u₀.2).1
      have hebf0 : g eb (u₀ : L) = 0 := (hg.symm.eq eb (u₀ : L)).trans (horth_sub u₀ u₀.2).2
      let G₀_mod : Submodule ℝ L := Submodule.span ℝ {e, eb, (u₀ : L)}
      have hG₀_mem : ∀ x ∈ G₀_mod, ∃ c1 c2 c3 : ℝ, x = c1 • e + c2 • eb + c3 • (u₀ : L) := by
        intro x hx
        have hrng : ({e, eb, (u₀ : L)} : Set L) = Set.range ![e, eb, (u₀ : L)] := by
          ext z; constructor
          · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        change x ∈ Submodule.span ℝ {e, eb, (u₀ : L)} at hx
        rw [hrng] at hx
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
        exact ⟨c 0, c 1, c 2, by simpa [Fin.sum_univ_three, add_assoc] using hc.symm⟩
      let G₀ : LieSubalgebra ℝ L :=
        { G₀_mod with
          lie_mem' := fun {x y} hx hy ↦ by
            obtain ⟨x1, x2, x3, rfl⟩ := hG₀_mem x hx
            obtain ⟨y1, y2, y3, rfl⟩ := hG₀_mem y hy
            have heG : e ∈ G₀_mod := Submodule.subset_span (by simp)
            have hebG : eb ∈ G₀_mod := Submodule.subset_span (by simp)
            have hu0G : (u₀ : L) ∈ G₀_mod := Submodule.subset_span (by simp)
            have hebe_lie : ⁅eb, e⁆ = -(u₀ : L) :=
              (lie_skew eb e).symm.trans (congrArg Neg.neg heeb_lie)
            have hfe_lie : ⁅(u₀ : L), e⁆ = -⁅e, (u₀ : L)⁆ := (lie_skew (u₀ : L) e).symm
            have hfeb_lie : ⁅(u₀ : L), eb⁆ = -⁅eb, (u₀ : L)⁆ := (lie_skew (u₀ : L) eb).symm
            have hcomb :
                ⁅x1 • e + x2 • eb + x3 • (u₀ : L), y1 • e + y2 • eb + y3 • (u₀ : L)⁆ =
                  ((x1 * y3 - y1 * x3) * (om * μ) + (x2 * y3 - y2 * x3) * (ρ * μ)) • e +
                  ((x1 * y3 - y1 * x3) * (ρ * μ) - (x2 * y3 - y2 * x3) * (om * μ)) • eb +
                  (x1 * y2 - x2 * y1) • (u₀ : L) := by
              simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, heeb_lie, hebe_lie,
                hef_lie, hebf_lie, hfe_lie, hfeb_lie]
              module
            rw [hcomb]
            exact Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ heG) (Submodule.smul_mem _ _ hebG))
              (Submodule.smul_mem _ _ hu0G) }
      let H₀_mod : Submodule ℝ L :=
        { carrier := {u : L | u ∈ H_sub ∧ g u (u₀ : L) = 0}
          add_mem' := fun {u v} ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ ↦
            ⟨H_sub.add_mem hu1 hv1, by rw [map_add, LinearMap.add_apply, hu2, hv2, add_zero]⟩
          zero_mem' := ⟨H_sub.zero_mem, by simp⟩
          smul_mem' := fun r {u} ⟨hu1, hu2⟩ ↦
            ⟨H_sub.smul_mem r hu1,
              by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hu2, mul_zero]⟩ }
      let H₀ : LieSubalgebra ℝ L :=
        { H₀_mod with
          lie_mem' := fun {u v} ⟨hu1, _⟩ ⟨hv1, _⟩ ↦
            ⟨H_sub.lie_mem hu1 hv1, hcomm_orth ⟨u, hu1⟩ ⟨v, hv1⟩⟩ }
      have hcomm_G₀_H₀ : ∀ x ∈ G₀, ∀ y ∈ H₀, ⁅x, y⁆ = 0 := by
        intro x hx y ⟨hyH, hyorth⟩
        obtain ⟨c1, c2, c3, rfl⟩ := hG₀_mem x hx
        let y' : H_sub := ⟨y, hyH⟩
        have hy1 : ⁅e, y⁆ = 0 := by
          have h := hAe y'; rw [heeb_lie, hA0] at h; simpa [y', hyorth] using h
        have hy2 : ⁅eb, y⁆ = 0 := by
          have h := hBeb y'; rw [heeb_lie, hB0] at h; simpa [y', hyorth] using h
        have hy3 : ⁅(u₀ : L), y⁆ = 0 := by simpa [y'] using congrArg Subtype.val (had_u0 y')
        simp [add_lie, smul_lie, hy1, hy2, hy3]
      have horth_G₀_H₀ : ∀ x ∈ G₀, ∀ y ∈ H₀, g x y = 0 := by
        intro x hx y ⟨hyH, hyorth⟩
        obtain ⟨c1, c2, c3, rfl⟩ := hG₀_mem x hx
        rw [hg.symm.eq _ y]
        simp only [map_add, map_smul, smul_eq_mul, (horth_sub y hyH).1, (horth_sub y hyH).2,
          hyorth, mul_zero, add_zero]
      have hcompl : IsCompl G₀.toSubmodule H₀.toSubmodule := by
        refine IsCompl.of_eq ?_ ?_
        · rw [Submodule.eq_bot_iff]; intro x ⟨hxG, hxH, hxorth⟩
          obtain ⟨c1, c2, c3, rfl⟩ := hG₀_mem x hxG
          obtain ⟨hxe, hxeb⟩ := horth_sub _ hxH
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hee, heb, heeb, hebe, (horth_sub u₀ u₀.2).1, (horth_sub u₀ u₀.2).2] at hxe hxeb
          have hc1 : c1 = 0 := by linarith
          have hc2 : c2 = 0 := by linarith
          simp only [hc1, hc2, zero_smul, zero_add, map_smul, LinearMap.smul_apply,
            smul_eq_mul] at hxorth ⊢
          have hc3 : c3 = 0 := (mul_eq_zero.mp hxorth).resolve_right hμ_ne
          simp [hc3]
        · rw [eq_top_iff]; intro x _
          obtain ⟨u, hu, w, hw, rfl⟩ :=
            Submodule.mem_sup.mp (htop_sub ▸ Submodule.mem_top : x ∈ _)
          obtain ⟨c1, c2, rfl⟩ := Submodule.mem_span_pair.mp hw
          let c3 : ℝ := g u (u₀ : L) / μ
          let u_orth : L := u - c3 • (u₀ : L)
          have hu_orth_mem : u_orth ∈ H₀.toSubmodule := by
            refine ⟨H_sub.sub_mem hu (H_sub.smul_mem c3 u₀.2), ?_⟩
            simp only [u_orth, c3, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
              smul_eq_mul, show g (u₀ : L) (u₀ : L) = μ from rfl]
            field_simp; ring
          have hw_mem : (c1 • e + c2 • eb + c3 • (u₀ : L)) ∈ G₀.toSubmodule :=
            Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          have hsum : u + (c1 • e + c2 • eb) = (c1 • e + c2 • eb + c3 • (u₀ : L)) + u_orth := by
            simp only [u_orth]; abel
          rw [hsum]; exact Submodule.mem_sup.mpr ⟨_, hw_mem, _, hu_orth_mem, rfl⟩
      let eG : G₀ := ⟨e, Submodule.subset_span (by simp)⟩
      let ebG : G₀ := ⟨eb, Submodule.subset_span (by simp)⟩
      let fG : G₀ := ⟨(u₀ : L), Submodule.subset_span (by simp)⟩
      have heeG : subalgebraBilin g G₀ eG eG = 0 := by simpa [subalgebraBilin_apply, eG] using hee
      have hebG : subalgebraBilin g G₀ ebG ebG = 0 := by
        simpa [subalgebraBilin_apply, ebG] using heb
      have heebG : subalgebraBilin g G₀ eG ebG = 1 := by
        simpa [subalgebraBilin_apply, eG, ebG] using heeb
      have hefG : subalgebraBilin g G₀ eG fG = 0 := by simpa [subalgebraBilin_apply, eG, fG]
      have hebfG : subalgebraBilin g G₀ ebG fG = 0 := by simpa [subalgebraBilin_apply, ebG, fG]
      have hffG : subalgebraBilin g G₀ fG fG = μ := by simp [subalgebraBilin_apply, fG, μ]
      have hLor_G₀ : IsLorentzianBilin (subalgebraBilin g G₀) := by
        refine isLorentzianBilin_of_hyperbolic_split (subalgebraBilin g G₀)
          (subalgebraBilin_isSymm hg.symm G₀) eG ebG (Submodule.span ℝ {fG}) heeG hebG heebG
          (fun u hu ↦ by
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
            simpa [subalgebraBilin_apply, eG, fG] using mul_eq_zero_of_right c hef0)
          (fun u hu ↦ by
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
            simpa [subalgebraBilin_apply, ebG, fG] using mul_eq_zero_of_right c hebf0)
          (fun u hu hne ↦ by
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
            have hc : c ≠ 0 := fun h0 ↦ hne (by simp [h0])
            simp only [subalgebraBilin_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
            have hcsq : 0 < c * c := mul_self_pos.mpr hc
            have hval : c * (c * g (fG : L) (fG : L)) = (c * c) * μ := by simp [fG, μ]; ring
            rw [hval]; exact mul_pos hcsq hμ_pos)
          (fun ⟨x, hx⟩ ↦ by
            obtain ⟨c1, c2, c3, hxeq⟩ := hG₀_mem x hx
            refine ⟨c1, c2, c3 • fG, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), ?_⟩
            ext; simpa [eG, ebG, fG, add_assoc] using hxeq)
      have hEuc_H₀ : IsEuclideanBilin (subalgebraBilin g H₀) :=
        isEuclideanBilin_subalgebraBilin hg.symm H₀ fun u ⟨huH, _⟩ hne ↦ hposH u huH hne
      let φ_split : (G₀ × H₀) ≃ₗ⁅ℝ⁆ L := orthogonalProdLieEquiv hcompl hcomm_G₀_H₀
      have hφ_split : IsMetricLieEquiv
          (prodBilin (subalgebraBilin g G₀) (subalgebraBilin g H₀)) g φ_split :=
        isMetricLieEquiv_orthogonalProdLieEquiv hg.symm hcompl hcomm_G₀_H₀ horth_G₀_H₀
      have hnd_prod := (isLorentzianBilin_prodBilin hLor_G₀ hEuc_H₀).nondegenerate
      have hsp_G₀ : Submodule.span ℝ {eG, ebG, fG} = ⊤ := by
        rw [eq_top_iff]; rintro ⟨x, hx⟩ _
        obtain ⟨c1, c2, c3, rfl⟩ := hG₀_mem x hx
        change c1 • eG + c2 • ebG + c3 • fG ∈ Submodule.span ℝ {eG, ebG, fG}
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      obtain ⟨hricG_ee, hricG_eeb, hricG_ff⟩ := ricci_zz_3d_formulas hLor_G₀ hμ_pos hsp_G₀
        heeG hebG heebG hefG hebfG hffG
        (Subtype.ext heeb_lie) (Subtype.ext hef_lie) (Subtype.ext hebf_lie)
      have hricL_G₀ : ∀ x y : G₀,
          ricciBilin g hg.nondegenerate (x : L) (y : L) =
            ricciBilin (subalgebraBilin g G₀) hLor_G₀.nondegenerate x y := fun x y ↦ by
        have hx : (x : L) = φ_split (x, 0) := by simp [φ_split]
        have hy : (y : L) = φ_split (y, 0) := by simp [φ_split]
        rw [hx, hy, hφ_split.ricciBilin_eq hnd_prod hg.nondegenerate,
          ricciBilin_prodBilin hLor_G₀.nondegenerate hEuc_H₀.nondegenerate]; simp
      have hricL_H₀ : ∀ x y : H₀,
          ricciBilin g hg.nondegenerate (x : L) (y : L) =
            ricciBilin (subalgebraBilin g H₀) hEuc_H₀.nondegenerate x y := fun x y ↦ by
        have hx : (x : L) = φ_split (0, x) := by simp [φ_split]
        have hy : (y : L) = φ_split (0, y) := by simp [φ_split]
        rw [hx, hy, hφ_split.ricciBilin_eq hnd_prod hg.nondegenerate,
          ricciBilin_prodBilin hLor_G₀.nondegenerate hEuc_H₀.nondegenerate]; simp
      have hL_ee : ricciBilin g hg.nondegenerate e e = -b := by
        rw [← apply_ricciOp, hRice, map_sub, map_smul, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hee, hebe]; ring
      have hL_eeb : ricciBilin g hg.nondegenerate e eb = a := by
        rw [← apply_ricciOp, hRice, map_sub, map_smul, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, heeb, heb]; ring
      have hL_ff : ricciBilin g hg.nondegenerate (u₀ : L) (u₀ : L) = α * μ := by
        rw [← apply_ricciOp, hRicH (u₀ : L) (hmem_H.mp u₀.2), map_smul, LinearMap.smul_apply,
          smul_eq_mul]
      have eq_b : b = (1 + 2 * om) * ρ * μ := by
        have h := (hL_ee.symm.trans (hricL_G₀ eG eG)).trans hricG_ee; linarith
      have eq_a : a = (om + 1 / 2) * μ := by
        have h := (hL_eeb.symm.trans (hricL_G₀ eG ebG)).trans hricG_eeb; linarith
      have eq_α : α = -μ * (2 * ρ ^ 2 + 1 / 2) := by
        have h := (hL_ff.symm.trans (hricL_G₀ fG fG)).trans hricG_ff
        have h1 : μ * (α + μ * (2 * ρ ^ 2 + 1 / 2)) = 0 := by linear_combination h
        linarith [(mul_eq_zero.mp h1).resolve_left hμ_ne]
      have hα_neg : α < 0 := by nlinarith [sq_nonneg ρ, hμ_pos]
      have haa : a - α = 2 * b * ρ := by simp only [ρ]; field_simp [hb]
      have hom4 : 4 * om = 4 * ρ ^ 2 - 1 := by simp only [om, ρ]; field_simp [hb]; ring
      have hsolve : ∀ (om' ρ' μ' : ℝ),
          b = (1 + 2 * om') * ρ' * μ' →
          a = (om' + 1 / 2) * μ' →
          α = -μ' * (2 * ρ' ^ 2 + 1 / 2) →
          a - α = 2 * b * ρ' →
          4 * om' = 4 * ρ' ^ 2 - 1 →
          ρ' ^ 2 = 3 / 4 ∧ om' = 1 / 2 ∧ μ' = -α / 2 := by
        intro om' ρ' μ' eq_b' eq_a' eq_α' haa' hom4'
        have ha_val' : a = -α / 2 := by
          linear_combination eq_a' + (1 / 2 : ℝ) * eq_α' + (μ' / 4) * hom4'
        have h2_α' : -3 / 2 * α = 2 * b * ρ' := by linarith [ha_val', haa']
        have hb_sq' : b ^ 2 = 3 / 4 * α ^ 2 := by
          have hb_ρα' : b = -ρ' * α := by
            calc b = (1 + 2 * om') * ρ' * μ' := eq_b'
              _ = ρ' * (μ' * (2 * ρ' ^ 2 + 1 / 2)) := by
                linear_combination (1 / 2 : ℝ) * ρ' * μ' * hom4'
              _ = -ρ' * α := by linear_combination ρ' * eq_α'
          linear_combination b * hb_ρα' + (α / 2) * h2_α'
        have hρ_sq' : ρ' ^ 2 = 3 / 4 := by
          have h3 : 4 * b ^ 2 * ρ' ^ 2 = 9 / 4 * α ^ 2 := by
            linear_combination (-2 * b * ρ' + 3 / 2 * α) * h2_α'
          have h4 : 3 * α ^ 2 * (ρ' ^ 2 - 3 / 4) = 0 := by
            linear_combination h3 - 4 * ρ' ^ 2 * hb_sq'
          have hα2 : 3 * α ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hα_neg.ne)
          linarith [(mul_eq_zero.mp h4).resolve_left hα2]
        have hom_val' : om' = 1 / 2 := by linarith [hom4', hρ_sq']
        have hμ_val' : μ' = -α / 2 := by
          have h : α = -2 * μ' := by linear_combination eq_α' - 2 * μ' * hρ_sq'
          linarith
        exact ⟨hρ_sq', hom_val', hμ_val'⟩
      obtain ⟨hρ_sq, hom_val, hμ_val⟩ := hsolve om ρ μ eq_b eq_a eq_α haa hom4
      have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = 2 * ρ / Real.sqrt 3 := ⟨_, rfl⟩
      have hε_sq : ε ^ 2 = 1 := by rw [hε_def, div_pow, hs3_sq]; linarith [hρ_sq]
      have hε_cases : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε_sq
      have hρ_val : ρ = ε * Real.sqrt 3 / 2 := by rw [hε_def]; field_simp [hs3_pos.ne']
      have hef_G₀ : ⁅eG, fG⁆ = (-α / 4) • (eG + (ε * Real.sqrt 3) • ebG) := Subtype.ext (by
        change ⁅e, (u₀ : L)⁆ = (-α / 4) • (e + (ε * Real.sqrt 3) • eb)
        rw [hef_lie, hom_val, hρ_val, hμ_val]
        module)
      have hebf_G₀ : ⁅ebG, fG⁆ = (-α / 4) • ((ε * Real.sqrt 3) • eG - ebG) := Subtype.ext (by
        change ⁅eb, (u₀ : L)⁆ = (-α / 4) • ((ε * Real.sqrt 3) • e - eb)
        rw [hebf_lie, hom_val, hρ_val, hμ_val]
        module)
      obtain ⟨φ₀, hφ₀⟩ := exists_isMetricLieEquiv_sl2_of_zz hLor_G₀.symm hα_neg hε_cases hsp_G₀
        heeG hebG heebG hefG hebfG (hffG.trans hμ_val)
        (Subtype.ext heeb_lie) hef_G₀ hebf_G₀
      have hEin_H₀ : IsEinsteinLieAlgebra (subalgebraBilin g H₀) hEuc_H₀.nondegenerate α := by
        rw [isEinsteinLieAlgebra_iff_ricciBilin_self hEuc_H₀.symm hEuc_H₀.nondegenerate]
        intro u
        rw [← hricL_H₀ u u, ← apply_ricciOp, hRicH (u : L) (hmem_H.mp u.2.1),
          map_smul, LinearMap.smul_apply, smul_eq_mul, subalgebraBilin_apply]
      have hdim_split : Module.finrank ℝ G₀ + Module.finrank ℝ H₀ = Module.finrank ℝ L := by
        simpa [Module.finrank_prod] using φ_split.toLinearEquiv.finrank_eq
      have hdim_G₀ : Module.finrank ℝ G₀ = 3 := φ₀.toLinearEquiv.finrank_eq.trans finrank_sl2
      rcases eq_or_lt_of_le hdim with hdim3 | hdim_gt3
      · left
        have hdim_H₀ : Module.finrank ℝ H₀ = 0 := by omega
        have hsub_H₀ : Subsingleton H₀ := Module.finrank_zero_iff.mp hdim_H₀
        let p1 : G₀ ≃ₗ⁅ℝ⁆ (G₀ × H₀) :=
          { toFun := fun x ↦ (x, 0)
            invFun := Prod.fst
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl (@Subsingleton.elim H₀ hsub_H₀ 0 y)
            map_add' := fun _ _ ↦ Prod.ext rfl (@Subsingleton.elim H₀ hsub_H₀ _ _)
            map_smul' := fun _ _ ↦ Prod.ext rfl (@Subsingleton.elim H₀ hsub_H₀ _ _)
            map_lie' := fun {_ _} ↦ Prod.ext rfl (@Subsingleton.elim H₀ hsub_H₀ _ _) }
        have hp1 : IsMetricLieEquiv (subalgebraBilin g G₀)
            (prodBilin (subalgebraBilin g G₀) (subalgebraBilin g H₀)) p1 :=
          (isMetricLieEquiv_iff _ _ _).mpr fun u v ↦ by
            rw [prodBilin_apply]
            change subalgebraBilin g G₀ u v + subalgebraBilin g H₀ 0 0 = subalgebraBilin g G₀ u v
            simp only [map_zero, add_zero]
        exact ⟨hdim3.symm, hα_neg, (p1.trans φ_split).symm.trans φ₀,
          (hp1.trans hφ_split).symm.trans hφ₀⟩
      · right
        let prodCongr : (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × H₀) ≃ₗ⁅ℝ⁆ (G₀ × H₀) :=
          { φ₀.symm.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ H₀) with
            map_lie' := fun {x y} ↦ Prod.ext (φ₀.symm.map_lie x.1 y.1) rfl }
        have hprodCongr : IsMetricLieEquiv
            (prodBilin (sl2LorentzBilin α) (subalgebraBilin g H₀))
            (prodBilin (subalgebraBilin g G₀) (subalgebraBilin g H₀)) prodCongr :=
          (isMetricLieEquiv_iff _ _ _).mpr fun x y ↦ by
            simp only [prodBilin_apply]
            change subalgebraBilin g G₀ (φ₀.symm x.1) (φ₀.symm y.1) +
                subalgebraBilin g H₀ x.2 y.2 =
              sl2LorentzBilin α x.1 y.1 + subalgebraBilin g H₀ x.2 y.2
            rw [hφ₀.symm.apply]
        exact ⟨hdim_gt3, hα_neg, H₀, hEuc_H₀, hEin_H₀, prodCongr.trans φ_split,
          hprodCongr.trans hφ_split⟩
    · rcases hCases with ⟨_, hα, φ, hφ⟩ | ⟨_, hα, H₀, hEuc₀, hEin₀, φ, hφ⟩
      · exact (hφ.hasHarmonicCurvature_iff hg.nondegenerate
          (isLorentzianBilin_sl2LorentzBilin hα).nondegenerate).mpr
          (hasHarmonicCurvature_sl2LorentzBilin hα)
      · have hLor_sl2 := isLorentzianBilin_sl2LorentzBilin hα
        have hnd_prod := (isLorentzianBilin_prodBilin hLor_sl2 hEuc₀).nondegenerate
        have hHarm_prod : HasHarmonicCurvature
            (prodBilin (sl2LorentzBilin α) (subalgebraBilin g H₀)) hnd_prod :=
          (hasHarmonicCurvature_prodBilin_iff hLor_sl2.nondegenerate hEuc₀.nondegenerate).mpr
            ⟨hasHarmonicCurvature_sl2LorentzBilin hα, hEin₀.hasHarmonicCurvature hEuc₀.symm⟩
        exact (hφ.hasHarmonicCurvature_iff hnd_prod hg.nondegenerate).mp hHarm_prod
  refine ⟨hiff, fun hHarm hp ↦ ?_⟩
  rcases hiff.mp hHarm with ⟨_, hα, φ, hφ⟩ | ⟨_, hα, H₀, hEuc₀, _, φ, hφ⟩
  · exact not_isRicciParallel_sl2LorentzBilin hα
      ((hφ.isRicciParallel_iff hg.nondegenerate
        (isLorentzianBilin_sl2LorentzBilin hα).nondegenerate).mp hp)
  · have hLor_sl2 := isLorentzianBilin_sl2LorentzBilin hα
    have hnd_prod := (isLorentzianBilin_prodBilin hLor_sl2 hEuc₀).nondegenerate
    have hp_prod := (hφ.isRicciParallel_iff hnd_prod hg.nondegenerate).mpr hp
    exact not_isRicciParallel_sl2LorentzBilin hα
      ((isRicciParallel_prodBilin_iff hLor_sl2.nondegenerate hEuc₀.nondegenerate).mp hp_prod).1

end ClassificationZZ

/-! ### 5. Concrete 5D Product Witness (`sl(2, ℝ) × aff(2, ℝ)`) -/

section Witness5D

/-- **5D Product Witness (`dim L = 5 > 3`)** for Case 2 of Theorem `\ref{mainbiszz}`:
`sl(2, ℝ) × Aff2` with `prodBilin (sl2LorentzBilin (-1)) aff2Bilin` has dimension `5 > 3`,
is Lorentzian, has `{n-2, z\bar{z}}` Ricci normal form with unique real eigenvalue `-1`,
has harmonic curvature, and is not Ricci-parallel. -/
theorem witness_harmonicZZ_product_5d :
    let g := prodBilin (sl2LorentzBilin (-1)) aff2Bilin
    have hg : IsLorentzianBilin g :=
      isLorentzianBilin_prodBilin (isLorentzianBilin_sl2LorentzBilin (by norm_num))
        isEuclideanBilin_aff2Bilin
    Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × Aff2) = 5 ∧
    IsLorentzianBilin g ∧
    IsZZNormalForm g (ricciOp g hg.nondegenerate) ∧
    HasHarmonicCurvature g hg.nondegenerate ∧
    ¬ IsRicciParallel g hg.nondegenerate := by
  intro g hg
  have hneg1 : (-1 : ℝ) < 0 := by norm_num
  have hLor1 := isLorentzianBilin_sl2LorentzBilin hneg1
  have hEuc2 := isEuclideanBilin_aff2Bilin
  have hdim : Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × Aff2) = 5 := by
    rw [Module.finrank_prod, finrank_sl2, finrank_aff2]
  have hHarm : HasHarmonicCurvature g hg.nondegenerate :=
    (hasHarmonicCurvature_prodBilin_iff hLor1.nondegenerate hEuc2.nondegenerate).mpr
      ⟨hasHarmonicCurvature_sl2LorentzBilin hneg1,
        isEinsteinLieAlgebra_aff2Bilin.hasHarmonicCurvature hEuc2.symm⟩
  have hnPar : ¬ IsRicciParallel g hg.nondegenerate := fun hp ↦
    not_isRicciParallel_sl2LorentzBilin hneg1
      ((isRicciParallel_prodBilin_iff hLor1.nondegenerate hEuc2.nondegenerate).mp hp).1
  obtain ⟨u1, e1, eb1, a, b, hb, hli1, hsp1, huu1, hue1, hee1, heb1, heeb1, hfu1, hfe1, hfeb1⟩ :=
    exists_zzNormalForm_ricciOp_sl2LorentzBilin hneg1
  let i₀ : Fin (Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) - 2) :=
    ⟨0, by rw [finrank_sl2]; norm_num⟩
  let u_prod : Fin (Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × Aff2) - 2) →
      LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × Aff2 :=
    fun k ↦
      if k.val = 0 then (u1 i₀, 0)
      else if k.val = 1 then (0, aff2E0)
      else (0, aff2E1)
  let e_prod : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × Aff2 := (e1, 0)
  let eb_prod : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × Aff2 := (eb1, 0)
  have hu0_norm : sl2LorentzBilin (-1) (u1 i₀) (u1 i₀) = 1 := by simpa using huu1 i₀ i₀
  have hebe1 : sl2LorentzBilin (-1) eb1 e1 = 1 := (hLor1.symm.eq eb1 e1).trans heeb1
  have huu_prod : ∀ i j, g (u_prod i) (u_prod j) = if i = j then 1 else 0 := by
    intro i j
    have hi_lt : i.val < 3 := by omega
    have hj_lt : j.val < 3 := by omega
    rw [if_congr Fin.ext_iff rfl rfl]
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hi | hi | hi <;>
      rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with hj | hj | hj <;>
      simp [u_prod, hi, hj, g, hu0_norm]
  have hue_prod : ∀ i, g (u_prod i) e_prod = 0 ∧ g (u_prod i) eb_prod = 0 := by
    intro i
    have hi_lt : i.val < 3 := by omega
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hi | hi | hi <;>
      simp [u_prod, hi, e_prod, eb_prod, g, (hue1 i₀).1, (hue1 i₀).2]
  have hli_prod : LinearIndependent ℝ (Sum.elim u_prod ![e_prod, eb_prod]) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hc
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hci : ∀ i, c (Sum.inl i) = 0 := fun i ↦ by
      have h := congrArg (fun z ↦ g z (u_prod i)) hc
      simp only [map_add, map_sum, map_smul, map_zero, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, huu_prod,
        hg.symm.eq e_prod (u_prod i), hg.symm.eq eb_prod (u_prod i),
        (hue_prod i).1, (hue_prod i).2, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero] at h
      exact h
    have hc0 : c (Sum.inr 0) = 0 := by
      have h := congrArg (fun z ↦ g z eb_prod) hc
      simp only [map_add, map_sum, map_smul, map_zero, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
        fun i ↦ (hue_prod i).2, e_prod, eb_prod, g, prodBilin_apply, heeb1, heb1,
        map_zero, mul_zero, add_zero, Finset.sum_const_zero, zero_add, mul_one] at h
      exact h
    have hc1 : c (Sum.inr 1) = 0 := by
      have h := congrArg (fun z ↦ g z e_prod) hc
      simp only [map_add, map_sum, map_smul, map_zero, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
        fun i ↦ (hue_prod i).1, e_prod, eb_prod, g, prodBilin_apply, hee1, hebe1,
        map_zero, mul_zero, add_zero, Finset.sum_const_zero, zero_add, mul_one] at h
      exact h
    rintro (i | j)
    · exact hci i
    · fin_cases j <;> assumption
  have hsp_prod : Submodule.span ℝ (Set.range (Sum.elim u_prod ![e_prod, eb_prod])) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank hli_prod (by simp [hdim])
  have hEin_op := (isEinsteinLieAlgebra_iff aff2Bilin hEuc2.nondegenerate (-1)).mp
    isEinsteinLieAlgebra_aff2Bilin
  have hZZ : IsZZNormalForm g (ricciOp g hg.nondegenerate) := by
    refine ⟨by omega, u_prod, e_prod, eb_prod, fun _ ↦ -1, a, b, hb, hli_prod, hsp_prod,
      huu_prod, hue_prod, by simp [g, e_prod, hee1], by simp [g, eb_prod, heb1],
      by simp [g, e_prod, eb_prod, heeb1], fun i ↦ ?_, ?_, ?_⟩
    · have hi_lt : i.val < 3 := by omega
      rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hi | hi | hi <;>
        simp [u_prod, hi, g, ricciOp_prodBilin hLor1.nondegenerate hEuc2.nondegenerate,
          hfu1 i₀, hEin_op]
    · simp [e_prod, eb_prod, g, ricciOp_prodBilin hLor1.nondegenerate hEuc2.nondegenerate, hfe1]
    · simp [e_prod, eb_prod, g, ricciOp_prodBilin hLor1.nondegenerate hEuc2.nondegenerate, hfeb1]
  exact ⟨hdim, hg, hZZ, hHarm, hnPar⟩

end Witness5D

end Papers.arxiv_2402_16381
