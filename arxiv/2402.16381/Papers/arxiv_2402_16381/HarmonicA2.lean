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

public import Papers.arxiv_2402_16381.CodazziCharacterization
public import Papers.arxiv_2402_16381.HarmonicSL2
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Harmonic Curvature for Lorentzian Lie Algebras of Type `{n, a2, α}` (`α ≠ a`)

Formalizes Section 5 and Appendix 7.6 of Aberaouze–Boucetta (`arXiv:2402.16381v1`) for
finite-dimensional real Lorentzian Lie algebras `(L, g)` whose Ricci operator has type `{n, a2}`
with unique spatial eigenvalue `α ≠ a`, generalized to both signs `ε ∈ {1, -1}`
(`IsA2SignedEigenspaceDecomp`) and specialized to `ε = 1` (`IsA2EigenspaceDecomp`).

## Main declarations

- `codazzi_a2Signed_single_bracket_form`: single-eigenspace `{n, a2}` Codazzi bracket form
  `\eqref{b2a}` (`main.tex:1462`).
- `ricciBilin_a2_eb_eb`: formula for `ric(eb, eb)` forcing `X ≠ 0` (Proposition `\ref{para2}`,
  `main.tex:1468-1505`).
- `jacobi_a2_vanishing`: vanishing of `A₀`, `B₀`, `μ`, and `g X ⁅u, v⁆` from the Jacobi identity
  (`main.tex:1508-1558`).
- `ricciBilin_a2_formulas`: all six Ricci formulas under the solved `{n, a2}` bracket
  (Proposition `\ref{riccia21}`, `main.tex:1562-1568, 2719-2804`).
- `hasHarmonicCurvature_a2Signed_singleEigenvalue_iff` and
  `hasHarmonicCurvature_a2_singleEigenvalue_iff`: full characterization of harmonic curvature and
  non-Ricci-parallelism (Theorem `\ref{mainbisa2}`, `main.tex:1446-1450, 1571-1580`).
- `witness_harmonicA2_4d`: genuine 4-dimensional non-Ricci-parallel harmonic-curvature `{n, a2}`
  witnesses built from `Aff2` for both `ε = 1` and `ε = -1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16381

/-! ### 1. Orthogonal `{n, a2}` Splitting and Trace Helpers -/

section A2SplittingHelpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem lie_comm_neg {L : Type*} [LieRing L] (x y : L) : ⁅x, y⁆ = -⁅y, x⁆ :=
  (lie_skew x y).symm

private theorem mkA2ZeroDecomp {U : Submodule ℝ V} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {e eb : V} (htop : U ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u ∈ U, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1) :
    ∃ A₀ : V →ₗ[ℝ] V,
      IsA2SignedEigenspaceDecomp g A₀ (fun _ : Unit ↦ U) e eb (fun _ ↦ 0) 0 1 := by
  have hebe : g eb e = 1 := (hg.eq eb e).trans heeb
  let A₀ : V →ₗ[ℝ] V := (LinearMap.toSpanSingleton ℝ V e).comp (g.flip e)
  have hA₀ : ∀ x : V, A₀ x = g x e • e := fun _ ↦ rfl
  refine ⟨A₀, (isA2SignedEigenspaceDecomp_iff g A₀ _ e eb _ 0 1).mpr
    ⟨fun x y ↦ ?_, Or.inl rfl, Function.injective_of_subsingleton _, by simpa using htop,
      fun _ u hu ↦ horth u hu, hee, heb, heeb, fun _ u hu ↦ by simp [hA₀, (horth u hu).1],
      by simp [hA₀, hee], by simp [hA₀, hebe]⟩⟩
  simp only [hA₀, map_smul, LinearMap.smul_apply, smul_eq_mul, hg.eq e y]; ring

private theorem a2_pos {U : Submodule ℝ V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsLorentzianBilin g)
    {e eb : V} (htop : U ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u ∈ U, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1) :
    ∀ u ∈ U, u ≠ 0 → 0 < g u u := by
  obtain ⟨_, hdec⟩ := mkA2ZeroDecomp hg.symm htop horth hee heb heeb
  exact fun u hu hne ↦ hdec.pos_of_mem_iSup hg u (by simpa using hu) hne

private theorem a2_sub_mem {U : Submodule ℝ V} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {e eb : V} (htop : U ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u ∈ U, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1) (x : V) :
    x - g x eb • e - g x e • eb ∈ U := by
  obtain ⟨_, hdec⟩ := mkA2ZeroDecomp hg htop horth hee heb heeb
  simpa using hdec.sub_mem_iSup hg x

private theorem a2_mem_iff {U : Submodule ℝ V} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {e eb : V} (htop : U ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u ∈ U, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1) (x : V) :
    x ∈ U ↔ g x e = 0 ∧ g x eb = 0 :=
  ⟨fun hx ↦ horth x hx, fun ⟨hxe, hxeb⟩ ↦ by
    simpa [hxe, hxeb] using a2_sub_mem hg htop horth hee heb heeb x⟩

private theorem a2_eq_of_pairings {U : Submodule ℝ V} {g : LinearMap.BilinForm ℝ V}
    (hg : g.IsSymm) (hpos : ∀ u ∈ U, u ≠ 0 → 0 < g u u) {e eb : V}
    (htop : U ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u ∈ U, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1) {x y : V}
    (he : g x e = g y e) (heb' : g x eb = g y eb) (hU : ∀ u ∈ U, g x u = g y u) : x = y := by
  suffices h0 : x - y = 0 from sub_eq_zero.mp h0
  have hmem : x - y ∈ U := (a2_mem_iff hg htop horth hee heb heeb (x - y)).mpr
    ⟨by simp [map_sub, LinearMap.sub_apply, he], by simp [map_sub, LinearMap.sub_apply, heb']⟩
  by_contra hne
  have hp := hpos (x - y) hmem hne
  have hz : g (x - y) (x - y) = 0 := by
    rw [map_sub (g (x - y)) x y, hg.eq (x - y) x, hg.eq (x - y) y, hU (x - y) hmem, sub_self]
  linarith

private theorem a2_subalgebra_trace {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H : LieSubalgebra ℝ L) {e eb : L}
    (htop : H.toSubmodule ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u : H, g (u : L) e = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1)
    (bH : Module.Basis (Fin (Module.finrank ℝ H)) ℝ H)
    (hbH : ∀ i j, subalgebraBilin g H (bH i) (bH j) = if i = j then 1 else 0) :
    (∀ T : L →ₗ[ℝ] L, LinearMap.trace ℝ L T =
      g (T e) eb + g (T eb) e + ∑ i, g (T (bH i : L)) (bH i : L)) ∧
    (∀ S : H →ₗ[ℝ] H, LinearMap.trace ℝ H S = ∑ i, g (S (bH i) : L) (bH i : L)) := by
  have hsymm := hg.symm; have hnd := hg.nondegenerate
  have hpos := a2_pos hg htop (fun u hu ↦ horth ⟨u, hu⟩) hee heb heeb
  have hEucl := isEuclideanBilin_subalgebraBilin hsymm H hpos
  have hebe : g eb e = 1 := (hsymm.eq eb e).trans heeb
  let ιH : H →ₗ[ℝ] L :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrng : LinearMap.range ιH = H.toSubmodule := by
    ext x; exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  let v : Fin (Module.finrank ℝ H) ⊕ Fin 2 → L := Sum.elim (fun i ↦ (bH i : L)) ![e, eb]
  let d : Fin (Module.finrank ℝ H) ⊕ Fin 2 → L := Sum.elim (fun i ↦ (bH i : L)) ![eb, e]
  have hpair : ∀ p q, g (d p) (v q) = if p = q then 1 else 0 := by
    rintro (i | i) (j | j)
    · simpa [d, v, Sum.inl.injEq, subalgebraBilin_apply] using hbH i j
    · simp only [d, v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      fin_cases j <;> [exact (horth (bH i)).1; exact (horth (bH i)).2]
    · simp only [d, v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]; rw [hsymm.eq]
      fin_cases i <;> [exact (horth (bH j)).2; exact (horth (bH j)).1]
    · simp only [d, v, Sum.elim_inr, Sum.inr.injEq]
      fin_cases i <;> fin_cases j <;> simp [hee, heb, heeb, hebe]
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun c hc k ↦ by
    have hk := congrArg (fun z ↦ g (d k) z) hc
    simp only [map_sum, map_smul, map_zero, smul_eq_mul, hpair, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hk
    exact hk
  have hsp : Submodule.span ℝ (Set.range v) = ⊤ := by
    have hrng_v : Set.range v = (ιH '' Set.range bH) ∪ {e, eb} := by
      ext z; constructor
      · rintro ⟨i | j, rfl⟩
        · exact Or.inl ⟨bH i, ⟨i, rfl⟩, rfl⟩
        · fin_cases j <;> simp [v]
      · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | rfl | rfl)
        exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr 0, rfl⟩, ⟨Sum.inr 1, rfl⟩]
    rw [hrng_v, Submodule.span_union, ← Submodule.map_span, bH.span_eq, Submodule.map_top, hrng,
      htop]
  let B : Module.Basis (Fin (Module.finrank ℝ H) ⊕ Fin 2) ℝ L := Module.Basis.mk hli hsp.ge
  have hB : ∀ k, B k = v k := Module.Basis.mk_apply hli hsp.ge
  have hd : ∀ k, g.dualBasis hnd B k = d k := fun k ↦ by
    refine sub_eq_zero.mp (hnd.1 _ fun z ↦ ?_)
    have hzk : ∀ q, g (g.dualBasis hnd B k) (B q) = g (d k) (B q) := fun q ↦ by
      rw [LinearMap.BilinForm.apply_dualBasis_left, hB, hpair]
      by_cases hqk : q = k <;> simp [hqk, Ne.symm]
    have hle : Submodule.span ℝ (Set.range B) ≤
        LinearMap.ker (g (g.dualBasis hnd B k - d k)) := Submodule.span_le.mpr fun x hx ↦ by
      obtain ⟨q, rfl⟩ := hx
      exact LinearMap.mem_ker.mpr (by rw [map_sub, LinearMap.sub_apply, hzk q, sub_self])
    exact LinearMap.mem_ker.mp (hle (B.span_eq ▸ Submodule.mem_top))
  refine ⟨fun T ↦ ?_, fun S ↦ ?_⟩
  · rw [← LinearMap.BilinForm.metricTrace_compLeft g hnd T,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis g hnd _ B]
    simp only [LinearMap.BilinForm.compLeft_apply, hB, hd, Fintype.sum_sum_type,
      Fin.sum_univ_two, v, d, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  · rw [← LinearMap.BilinForm.metricTrace_compLeft (subalgebraBilin g H) hEucl.nondegenerate S,
      LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (subalgebraBilin g H)
        hEucl.nondegenerate _ bH (fun _ ↦ 1) (fun _ ↦ one_pow 2) hbH]
    simp

private theorem sum_onb_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {gH : LinearMap.BilinForm ℝ V} (hgH : gH.IsSymm) (bH : Module.Basis ι ℝ V)
    (hbH : ∀ i j, gH (bH i) (bH j) = if i = j then 1 else 0) (u v : V) :
    ∑ i, gH u (bH i) * gH v (bH i) = gH u v := by
  have hu : ∀ i, bH.repr u i = gH u (bH i) := fun i ↦ by
    conv_rhs => rw [← bH.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hbH,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [← bH.sum_repr u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hu,
    hgH.eq (bH _) v]

end A2SplittingHelpers

/-! ### 2. Single-Eigenspace `{n, a2}` Codazzi Bracket Form `\eqref{b2a}` -/

section SingleEigenvalueCodazzi

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- Single-eigenspace `{n, a2}` Codazzi bracket decomposition `\eqref{b2a}` (`main.tex:1462`),
generalized to `ε = 1 ∨ ε = -1`: when `F` is a `g`-self-adjoint Codazzi operator on `(L, g)`
satisfying `F|_H = α id_H`, `F e = a e`, `F eb = ε e + a eb` with `α ≠ a`, `H` is a Lie
subalgebra and `[e, eb]`, `[e, u]`, `[eb, u]` satisfy `\eqref{b2a}`. -/
theorem codazzi_a2Signed_single_bracket_form {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {F : L →ₗ[ℝ] L} {H : Submodule ℝ L} {e eb : L} {α a ε : ℝ}
    (hαa : α ≠ a) (hε : ε = 1 ∨ ε = -1)
    (htop : H ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u ∈ H, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1)
    (hFH : ∀ u ∈ H, F u = α • u) (hFe : F e = a • e) (hFeb : F eb = ε • e + a • eb)
    (hCod : IsCodazziOp g hg.nondegenerate F) :
    ∃ (H_sub : LieSubalgebra ℝ L) (μ : ℝ) (X : H_sub) (A₀ B₀ : H_sub →ₗ[ℝ] H_sub),
      H_sub.toSubmodule = H ∧
      IsGSkewAdjoint (subalgebraBilin g H_sub) A₀ ∧
      IsGSkewAdjoint (subalgebraBilin g H_sub) B₀ ∧
      ⁅e, eb⁆ = μ • e ∧
      (∀ u : H_sub, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e + (A₀ u : L)) ∧
      (∀ u : H_sub, ⁅eb, (u : L)⁆ =
        (ε * (2 / (a - α)) * g (X : L) (u : L)) • e - g (X : L) (u : L) • eb + (B₀ u : L)) := by
  have hsymm := hg.symm
  have hdec : IsA2SignedEigenspaceDecomp g F (fun _ : Unit ↦ H) e eb (fun _ : Unit ↦ α) a ε :=
    (isA2SignedEigenspaceDecomp_iff g F _ e eb _ a ε).mpr
      ⟨hCod.1, hε, Function.injective_of_subsingleton _, by simpa using htop,
        fun _ ↦ horth, hee, heb, heeb, fun _ ↦ hFH, hFe, hFeb⟩
  obtain ⟨heebe, hsub, hskew, hnull⟩ := (isCodazziOp_a2Signed_single_iff hg hαa hdec).mp hCod
  let H_sub : LieSubalgebra ℝ L := { H with lie_mem' := @fun u v hu hv ↦ hsub u hu v hv }
  have hpos : ∀ u ∈ H_sub, u ≠ 0 → 0 < g u u := fun u hu hne ↦
    a2_pos hg htop horth hee heb heeb u hu hne
  have hEucl := isEuclideanBilin_subalgebraBilin hsymm H_sub hpos
  have hndH := hEucl.nondegenerate
  let ιH : H_sub →ₗ[ℝ] L :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let projH : L →ₗ[ℝ] H_sub :=
    { toFun := fun w ↦ ⟨w - g w eb • e - g w e • eb, a2_sub_mem hsymm htop horth hee heb heeb w⟩
      map_add' := fun w₁ w₂ ↦ by ext; simp [map_add]; module
      map_smul' := fun c w ↦ by ext; simp [map_smul, smul_eq_mul]; module }
  have hprojH_pair : ∀ (w : L) (u : H_sub), g (projH w : L) (u : L) = g w (u : L) := by
    intro w u; obtain ⟨hue, hueb⟩ := horth u u.2
    simp [projH, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hsymm.eq e u, hsymm.eq eb u, hue, hueb]
  have hdecompL : ∀ w : L, w = g w eb • e + g w e • eb + (projH w : L) := fun w ↦ by
    change w = _ + (w - g w eb • e - g w e • eb); abel
  have hproj_eq0 : ∀ {w : L}, (∀ u ∈ H, g w u = 0) → (projH w : L) = 0 := fun {w} hw ↦ by
    exact congrArg Subtype.val (hndH.1 (projH w) fun u ↦ by
      rw [subalgebraBilin_apply, hprojH_pair]; exact hw u u.2)
  let φX : L →ₗ[ℝ] ℝ := (g.flip eb).comp (LieAlgebra.ad ℝ L e : L →ₗ[ℝ] L)
  let X : H_sub := (subalgebraBilin g H_sub).metricSharp hndH (φX.comp ιH)
  have hX : ∀ u : H_sub, g (X : L) (u : L) = g ⁅e, (u : L)⁆ eb := fun u ↦
    (subalgebraBilin_apply g H_sub _ _).symm.trans
      ((subalgebraBilin g H_sub).apply_metricSharp_apply hndH (φX.comp ιH) u)
  let A₀ : H_sub →ₗ[ℝ] H_sub := projH.comp ((LieAlgebra.ad ℝ L e : L →ₗ[ℝ] L).comp ιH)
  let B₀ : H_sub →ₗ[ℝ] H_sub := projH.comp ((LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L).comp ιH)
  have hA₀ : IsGSkewAdjoint (subalgebraBilin g H_sub) A₀ :=
    (isGSkewAdjoint_iff _ A₀).mpr fun u v ↦ by
      rw [subalgebraBilin_apply, subalgebraBilin_apply, hsymm.eq (u : L) (A₀ v : L)]
      change g (projH ⁅e, (u : L)⁆ : L) (v : L) = -g (projH ⁅e, (v : L)⁆ : L) (u : L)
      rw [hprojH_pair, hprojH_pair]; exact (hskew u u.2 v v.2).1
  have hB₀ : IsGSkewAdjoint (subalgebraBilin g H_sub) B₀ :=
    (isGSkewAdjoint_iff _ B₀).mpr fun u v ↦ by
      rw [subalgebraBilin_apply, subalgebraBilin_apply, hsymm.eq (u : L) (B₀ v : L)]
      change g (projH ⁅eb, (u : L)⁆ : L) (v : L) = -g (projH ⁅eb, (v : L)⁆ : L) (u : L)
      rw [hprojH_pair, hprojH_pair]; exact (hskew u u.2 v v.2).2
  refine ⟨H_sub, g ⁅e, eb⁆ eb, X, A₀, B₀, rfl, hA₀, hB₀, ?_, ?_, ?_⟩
  · conv_lhs => rw [hdecompL ⁅e, eb⁆]
    rw [hproj_eq0 fun u hu ↦ (hnull u hu).2.1, heebe, zero_smul, add_zero, add_zero]
  · intro u
    rw [hdecompL ⁅e, (u : L)⁆, (hnull u u.2).1, ← hX u]
    change _ + 0 • eb + (A₀ u : L) = _
    module
  · intro u
    obtain ⟨_, _, hube, hebu⟩ := hnull u u.2
    have heueb : g ⁅eb, (u : L)⁆ e = -g (X : L) (u : L) := by
      rw [hX u, lie_comm_neg eb (u : L), lie_comm_neg e (u : L), map_neg, map_neg,
        LinearMap.neg_apply, LinearMap.neg_apply, hube, neg_neg]
    rw [hdecompL ⁅eb, (u : L)⁆, hebu, heueb, ← hX u]
    change _ + _ + (B₀ u : L) = _
    rw [show (2 * ε / (a - α)) * g (X : L) (u : L) = ε * (2 / (a - α)) * g (X : L) (u : L) by
      ring]
    module

end SingleEigenvalueCodazzi

/-! ### 3. Proposition `\ref{para2}` and Jacobi Vanishing -/

section Para2AndJacobi

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

private theorem ricciBilin_a2_eb_eb_aux {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H_sub : LieSubalgebra ℝ L) {e eb : L} {μ c : ℝ} {X : H_sub} {A₀ B₀ : H_sub →ₗ[ℝ] H_sub}
    (htop : H_sub.toSubmodule ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u : H_sub, g (u : L) e = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1)
    (hA₀ : IsGSkewAdjoint (subalgebraBilin g H_sub) A₀)
    (hB₀ : IsGSkewAdjoint (subalgebraBilin g H_sub) B₀)
    (heeb_lie : ⁅e, eb⁆ = μ • e)
    (heu_lie : ∀ u : H_sub, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e + (A₀ u : L))
    (hebu_lie : ∀ u : H_sub, ⁅eb, (u : L)⁆ =
      (c * g (X : L) (u : L)) • e - g (X : L) (u : L) • eb + (B₀ u : L)) :
    ricciBilin g hg.nondegenerate eb eb = c *
      (2 * g (X : L) (X : L) +
        LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub)) := by
  have hsymm := hg.symm; have hnd := hg.nondegenerate
  have hpos := a2_pos hg htop (fun u hu ↦ horth ⟨u, hu⟩) hee heb heeb
  have hEucl := isEuclideanBilin_subalgebraBilin hsymm H_sub hpos
  have hndH := hEucl.nondegenerate
  obtain ⟨bH, hbH⟩ := hEucl.exists_orthonormal_basis
  obtain ⟨htrL, htrH⟩ := a2_subalgebra_trace hg H_sub htop horth hee heb heeb bH hbH
  have hebe : g eb e = 1 := (hsymm.eq eb e).trans heeb
  have horth' : ∀ u : H_sub, g e (u : L) = 0 ∧ g eb (u : L) = 0 := fun u ↦
    ⟨(hsymm.eq e u).trans (horth u).1, (hsymm.eq eb u).trans (horth u).2⟩
  have eqL := fun {p q : L} ↦ a2_eq_of_pairings hsymm hpos htop
    (fun u hu ↦ horth ⟨u, hu⟩) hee heb heeb (x := p) (y := q)
  have hskB : ∀ u v : H_sub, g (u : L) (B₀ v : L) = -g (B₀ u : L) (v : L) := fun u v ↦ by
    have h := (isGSkewAdjoint_iff _ B₀).mp hB₀ u v
    simp only [subalgebraBilin_apply] at h; linarith
  let H₀ := meanCurvVec (subalgebraBilin g H_sub) hndH
  have hmean : meanCurvVec g hnd = -μ • e + (H₀ : L) := eqL
    (by
      rw [apply_meanCurvVec, htrL]
      have hsum : ∑ i, g ⁅e, (bH i : L)⁆ (bH i : L) = 0 := by
        simp_rw [show ∀ i, g ⁅e, (bH i : L)⁆ (bH i : L) = g (A₀ (bH i) : L) (bH i : L) from
          fun i ↦ by rw [heu_lie (bH i)]; simp [(horth' (bH i)).1]]
        rw [← htrH A₀]; exact trace_eq_zero_of_isGSkewAdjoint hEucl.symm hndH hA₀
      simp [heeb_lie, hee, (horth H₀).1, hsum])
    (by
      rw [apply_meanCurvVec, htrL]
      have hsum : ∑ i, g ⁅eb, (bH i : L)⁆ (bH i : L) = 0 := by
        simp_rw [show ∀ i, g ⁅eb, (bH i : L)⁆ (bH i : L) = g (B₀ (bH i) : L) (bH i : L) from
          fun i ↦ by rw [hebu_lie (bH i)]; simp [(horth' (bH i)).1, (horth' (bH i)).2]]
        rw [← htrH B₀]; exact trace_eq_zero_of_isGSkewAdjoint hEucl.symm hndH hB₀
      simp [lie_comm_neg eb e, heeb_lie, heeb, (horth H₀).2, hsum])
    (fun v hv ↦ by
      rw [apply_meanCurvVec, htrL]
      have hsum : ∑ i, g ⁅v, (bH i : L)⁆ (bH i : L) =
          LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub ⟨v, hv⟩ : H_sub →ₗ[ℝ] H_sub) :=
        (htrH (LieAlgebra.ad ℝ H_sub ⟨v, hv⟩ : H_sub →ₗ[ℝ] H_sub)).symm
      have hv_H₀ : g (-μ • e + (H₀ : L)) v =
          LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub ⟨v, hv⟩ : H_sub →ₗ[ℝ] H_sub) := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          (horth' ⟨v, hv⟩).1, mul_zero, zero_add]
        simpa only [subalgebraBilin_apply] using
          apply_meanCurvVec (subalgebraBilin g H_sub) hndH ⟨v, hv⟩
      simp only [LieAlgebra.ad_apply]
      rw [hv_H₀, lie_comm_neg v e, lie_comm_neg v eb, heu_lie ⟨v, hv⟩, hebu_lie ⟨v, hv⟩]
      simp only [map_neg, map_add, map_sub, map_smul, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hee, heeb, hebe,
        (horth (A₀ ⟨v, hv⟩)).2, (horth (B₀ ⟨v, hv⟩)).1, hsum]; ring)
  have hJ_ebe : adJ g hnd eb e = μ • e + (X : L) := eqL
    (by simp [apply_adJ, hee, (horth X).1])
    (by simp [apply_adJ, heeb_lie, heeb, hebe, (horth X).2])
    (fun v hv ↦ by simp [apply_adJ, heu_lie ⟨v, hv⟩, hebe, (horth' ⟨v, hv⟩).1, (horth' _).2])
  have hJ_ebeb : adJ g hnd eb eb = -μ • eb + c • (X : L) := eqL
    (by simp [apply_adJ, lie_comm_neg eb e, heeb_lie, hebe, (horth X).1])
    (by simp [apply_adJ, (horth X).2, heb])
    (fun v hv ↦ by
      simp [apply_adJ, hebu_lie ⟨v, hv⟩, hebe, heb, (horth' ⟨v, hv⟩).2, (horth' _).2])
  have hJ_ebu : ∀ u : H_sub,
      adJ g hnd eb (u : L) = -(c * g (X : L) (u : L)) • e - g (X : L) (u : L) • eb := fun u ↦ eqL
    (by simp [apply_adJ, lie_comm_neg (u : L) e, heu_lie u, hebe, hee, (horth' (A₀ u)).2])
    (by simp [apply_adJ, lie_comm_neg (u : L) eb, hebu_lie u, hebe, heb, heeb, (horth' (B₀ u)).2])
    (fun v hv ↦ by simp [apply_adJ, (horth' ⟨⁅(u : L), v⁆, H_sub.lie_mem u.2 hv⟩).2,
      (horth' ⟨v, hv⟩).1, (horth' ⟨v, hv⟩).2])
  have htr1 : LinearMap.trace ℝ L ((LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L).comp
      (LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L)) = μ ^ 2 + LinearMap.trace ℝ H_sub (B₀.comp B₀) := by
    rw [htrL, htrH (B₀.comp B₀)]
    have h1 : g ⁅eb, ⁅eb, e⁆⁆ eb = μ ^ 2 := by
      rw [lie_comm_neg eb e, heeb_lie, lie_neg, lie_smul, lie_comm_neg eb e, heeb_lie]
      simp [heeb]; ring
    have h2 : ∀ i, g ⁅eb, ⁅eb, (bH i : L)⁆⁆ (bH i : L) =
        g ((B₀.comp B₀) (bH i) : L) (bH i : L) := fun i ↦ by
      rw [hebu_lie (bH i)]
      simp only [lie_add, lie_sub, lie_smul, lie_self, lie_comm_neg eb e, heeb_lie,
        hebu_lie (B₀ (bH i)), smul_zero, sub_zero, map_add, map_sub, map_neg, map_smul,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.comp_apply, (horth' (bH i)).1, (horth' (bH i)).2]; ring
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, lie_self, map_zero,
      LinearMap.zero_apply, add_zero, h1, h2]
  have htr2 : LinearMap.trace ℝ L ((gAdjoint g hnd (LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L)).comp
      (LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L)) =
      -2 * c * g (X : L) (X : L) - LinearMap.trace ℝ H_sub (B₀.comp B₀) := by
    rw [htrL, htrH (B₀.comp B₀)]
    have hsum_XX : ∑ i, g (X : L) (bH i : L) * g (X : L) (bH i : L) = g (X : L) (X : L) := by
      simpa only [subalgebraBilin_apply] using
        sum_onb_mul_eq (gH := subalgebraBilin g H_sub) hEucl.symm bH hbH X X
    have h1 : ∀ i, g ⁅eb, (bH i : L)⁆ ⁅eb, (bH i : L)⁆ =
        -2 * c * (g (X : L) (bH i : L) * g (X : L) (bH i : L)) -
          g ((B₀.comp B₀) (bH i) : L) (bH i : L) := fun i ↦ by
      rw [hebu_lie (bH i)]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, hee, heb, heeb, hebe,
        (horth (B₀ (bH i))).1, (horth (B₀ (bH i))).2, (horth' (B₀ (bH i))).1,
        (horth' (B₀ (bH i))).2, hskB]; ring
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, apply_gAdjoint, lie_self, map_zero,
      LinearMap.zero_apply, add_zero, zero_add, h1, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_XX]
  have htrJ : LinearMap.trace ℝ L ((adJ g hnd eb).comp (adJ g hnd eb)) =
      2 * μ ^ 2 - 4 * c * g (X : L) (X : L) := by
    have hskJb := (isGSkewAdjoint_iff g (adJ g hnd eb)).mp (isGSkewAdjoint_adJ hsymm hnd eb)
    rw [htrL]
    have ht1 : g (adJ g hnd eb (adJ g hnd eb e)) eb = μ ^ 2 - c * g (X : L) (X : L) := by
      rw [hskJb, hJ_ebe, hJ_ebeb]
      simp [heeb, (horth X).2, (horth' X).1]; ring
    have ht2 : g (adJ g hnd eb (adJ g hnd eb eb)) e = μ ^ 2 - c * g (X : L) (X : L) := by
      rw [hskJb, hJ_ebeb, hJ_ebe]
      simp [hebe, (horth X).1, (horth' X).2]; ring
    have ht3 : ∑ i, g (adJ g hnd eb (adJ g hnd eb (bH i : L))) (bH i : L) =
        -2 * c * g (X : L) (X : L) := by
      have hterm : ∀ i, g (adJ g hnd eb (adJ g hnd eb (bH i : L))) (bH i : L) =
          -2 * c * (g (X : L) (bH i : L) * g (X : L) (bH i : L)) := fun i ↦ by
        rw [hskJb, hJ_ebu (bH i)]
        simp [hee, heb, heeb, hebe]; ring
      have hs : ∑ i, g (X : L) (bH i : L) * g (X : L) (bH i : L) = g (X : L) (X : L) := by
        simpa only [subalgebraBilin_apply] using
          sum_onb_mul_eq (gH := subalgebraBilin g H_sub) hEucl.symm bH hbH X X
      simp_rw [hterm, ← Finset.mul_sum, hs]
    simp only [LinearMap.comp_apply, ht1, ht2, ht3]; ring
  have hXH₀ : g (X : L) (H₀ : L) =
      LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub) := by
    rw [hsymm.eq (X : L)]
    simpa only [subalgebraBilin_apply] using apply_meanCurvVec (subalgebraBilin g H_sub) hndH X
  have hmean_term : g ⁅meanCurvVec g hnd, eb⁆ eb = -μ ^ 2 -
      c * LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub) := by
    rw [hmean, add_lie, neg_smul, neg_lie, smul_lie, heeb_lie, lie_comm_neg (H₀ : L) eb,
      hebu_lie H₀]
    simp only [map_add, map_neg, map_sub, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, heeb, heb, (horth (B₀ H₀)).2, hXH₀]
    ring
  rw [ricciBilin_eq_trace_formula hsymm hnd eb eb, htr1, htr2, htrJ, hmean_term]; ring

/-- Proposition `\ref{para2}` (`main.tex:1468-1505`), generalized to `ε = 1 ∨ ε = -1`:
under the `{n, a2}` bracket `\eqref{b2a}`,
`ric(eb, eb) = ε * ρ * (2 * g X X + tr(ad_X^H))`, and `ric(eb, eb) = ε → X ≠ 0`. -/
theorem ricciBilin_a2_eb_eb {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H_sub : LieSubalgebra ℝ L) {e eb : L} {μ ε ρ : ℝ} {X : H_sub} {A₀ B₀ : H_sub →ₗ[ℝ] H_sub}
    (hε : ε = 1 ∨ ε = -1)
    (htop : H_sub.toSubmodule ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u : H_sub, g (u : L) e = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1)
    (hA₀ : IsGSkewAdjoint (subalgebraBilin g H_sub) A₀)
    (hB₀ : IsGSkewAdjoint (subalgebraBilin g H_sub) B₀)
    (heeb_lie : ⁅e, eb⁆ = μ • e)
    (heu_lie : ∀ u : H_sub, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e + (A₀ u : L))
    (hebu_lie : ∀ u : H_sub, ⁅eb, (u : L)⁆ =
      (ε * ρ * g (X : L) (u : L)) • e - g (X : L) (u : L) • eb + (B₀ u : L)) :
    ricciBilin g hg.nondegenerate eb eb = ε * ρ *
      (2 * g (X : L) (X : L) +
        LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub)) ∧
      (ricciBilin g hg.nondegenerate eb eb = ε → X ≠ 0) := by
  have hric := ricciBilin_a2_eb_eb_aux hg H_sub htop horth hee heb heeb hA₀ hB₀
    heeb_lie heu_lie hebu_lie
  refine ⟨hric, fun hε_eq hX0 ↦ ?_⟩
  rw [hric, hX0] at hε_eq
  simp only [Submodule.coe_zero, map_zero, mul_zero, add_zero] at hε_eq
  rcases hε with rfl | rfl <;> norm_num at hε_eq

/-- Jacobi identity vanishing proposition (`main.tex:1508-1558`): under the `{n, a2}` bracket
`\eqref{b2a}` with `X ≠ 0`, `A₀ = 0`, `B₀ = 0`, `μ = 0`, and `∀ u v : H_sub, g X ⁅u, v⁆ = 0`. -/
theorem jacobi_a2_vanishing {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H_sub : LieSubalgebra ℝ L) {e eb : L} {μ c : ℝ} {X : H_sub} {A₀ B₀ : H_sub →ₗ[ℝ] H_sub}
    (hX : X ≠ 0) (htop : H_sub.toSubmodule ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u : H_sub, g (u : L) e = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1)
    (hA₀ : IsGSkewAdjoint (subalgebraBilin g H_sub) A₀)
    (hB₀ : IsGSkewAdjoint (subalgebraBilin g H_sub) B₀)
    (heeb_lie : ⁅e, eb⁆ = μ • e)
    (heu_lie : ∀ u : H_sub, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e + (A₀ u : L))
    (hebu_lie : ∀ u : H_sub, ⁅eb, (u : L)⁆ =
      (c * g (X : L) (u : L)) • e - g (X : L) (u : L) • eb + (B₀ u : L)) :
    A₀ = 0 ∧ B₀ = 0 ∧ μ = 0 ∧ ∀ u v : H_sub, g (X : L) ⁅(u : L), (v : L)⁆ = 0 := by
  have hsymm := hg.symm
  have hpos := a2_pos hg htop (fun u hu ↦ horth ⟨u, hu⟩) hee heb heeb
  have hEucl := isEuclideanBilin_subalgebraBilin hsymm H_sub hpos
  have hndH := hEucl.nondegenerate
  have hebe : g eb e = 1 := (hsymm.eq eb e).trans heeb
  have hXX_pos : 0 < g (X : L) (X : L) := by
    simpa only [subalgebraBilin_apply] using hEucl.pos hX
  have hj1 : ∀ u : H_sub, g (X : L) (A₀ u : L) = 0 ∧
      -μ * g (X : L) (u : L) + g (X : L) (B₀ u : L) = 0 := fun u ↦ by
    have hj := lie_jacobi (u : L) e eb
    rw [heeb_lie, lie_comm_neg (u : L) e, heu_lie u, hebu_lie u] at hj
    simp only [lie_smul, lie_neg, lie_add, lie_sub, lie_self, smul_zero] at hj
    rw [lie_comm_neg (u : L) e, lie_comm_neg eb e, heeb_lie, heu_lie u, heu_lie (B₀ u),
      hebu_lie (A₀ u)] at hj
    have h1 : g (X : L) (A₀ u : L) = 0 := by
      have hp := congrArg (fun w ↦ g w e) hj
      simp only [map_add, map_sub, map_neg, map_smul, map_zero, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        smul_eq_mul, hee, hebe, (horth (A₀ u)).1, (horth (B₀ (A₀ u))).1,
        (horth (A₀ (B₀ u))).1] at hp
      linarith
    have h2 : -μ * g (X : L) (u : L) + g (X : L) (B₀ u : L) = 0 := by
      have hp := congrArg (fun w ↦ g w eb) hj
      simp only [map_add, map_sub, map_neg, map_smul, map_zero, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        smul_eq_mul, heeb, heb, (horth (A₀ u)).2, (horth (B₀ (A₀ u))).2,
        (horth (A₀ (B₀ u))).2, h1] at hp
      linarith
    exact ⟨h1, h2⟩
  have hAX : A₀ X = 0 := hndH.1 (A₀ X) fun u ↦ by
    have hsk := (isGSkewAdjoint_iff _ A₀).mp hA₀ X u
    simp only [subalgebraBilin_apply] at hsk ⊢; linarith [(hj1 u).1]
  have hBX : B₀ X = -μ • X := by
    rw [neg_smul]
    refine eq_neg_of_add_eq_zero_left (hndH.1 (B₀ X + μ • X) fun u ↦ ?_)
    have hsk := (isGSkewAdjoint_iff _ B₀).mp hB₀ X u
    simp only [subalgebraBilin_apply] at hsk ⊢
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith [(hj1 u).2]
  have hμ0 : μ = 0 := by
    have hsk := (isGSkewAdjoint_iff _ B₀).mp hB₀ X X
    simp only [subalgebraBilin_apply, hBX, map_smul, LinearMap.smul_apply, smul_eq_mul] at hsk
    exact (mul_eq_zero.mp (show μ * g (X : L) (X : L) = 0 by linarith)).resolve_right hXX_pos.ne'
  have hBX0 : B₀ X = 0 := by rw [hBX, hμ0, neg_zero, zero_smul]
  have hj2 : ∀ u v : H_sub, g (X : L) ⁅(u : L), (v : L)⁆ = 0 ∧
      A₀ ⁅u, v⁆ = g (X : L) (u : L) • A₀ v - g (X : L) (v : L) • A₀ u +
        ⁅u, A₀ v⁆ + ⁅A₀ u, v⁆ := fun u v ↦ by
    have hj := lie_jacobi e (u : L) (v : L)
    have huv : ⁅(u : L), (v : L)⁆ = ((⁅u, v⁆ : H_sub) : L) := rfl
    rw [huv, heu_lie ⁅u, v⁆, lie_comm_neg (v : L) e, heu_lie v, heu_lie u] at hj
    simp only [lie_add, lie_neg, lie_smul] at hj
    rw [lie_comm_neg (u : L) e, lie_comm_neg (v : L) e, heu_lie u, heu_lie v] at hj
    have hXuv : g (X : L) ⁅(u : L), (v : L)⁆ = 0 := by
      have hp := congrArg (fun w ↦ g w eb) hj
      have h_orth1 : g ⁅(u : L), (A₀ v : L)⁆ eb = 0 :=
        (horth ⟨_, H_sub.lie_mem u.2 (A₀ v).2⟩).2
      have h_orth2 : g ⁅(v : L), (A₀ u : L)⁆ eb = 0 :=
        (horth ⟨_, H_sub.lie_mem v.2 (A₀ u).2⟩).2
      simp only [map_add, map_neg, map_smul, map_zero, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, heeb, (horth (A₀ ⁅u, v⁆)).2,
        (horth (A₀ u)).2, (horth (A₀ v)).2, h_orth1, h_orth2] at hp
      rw [← huv] at hp; linarith
    have hAuv : A₀ ⁅u, v⁆ = g (X : L) (u : L) • A₀ v - g (X : L) (v : L) • A₀ u +
        ⁅u, A₀ v⁆ + ⁅A₀ u, v⁆ := Subtype.ext (sub_eq_zero.mp (by
      rw [← huv, hXuv, zero_smul, zero_add] at hj
      rw [← hj]
      push_cast
      rw [lie_comm_neg (A₀ u : L) (v : L)]
      module))
    exact ⟨hXuv, hAuv⟩
  let adX : H_sub →ₗ[ℝ] H_sub := (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub)
  have hA₀_eq : A₀ = 0 := eq_zero_of_isGSkewAdjoint_comm_eq_smul hEucl A₀ adX hA₀ hXX_pos.ne' (by
    refine LinearMap.ext fun v ↦ ?_
    have h := (hj2 X v).2
    rw [hAX, zero_lie, smul_zero, add_zero, sub_zero] at h
    change A₀ ⁅X, v⁆ - ⁅X, A₀ v⁆ = g (X : L) (X : L) • A₀ v; rw [h]; abel)
  have hj3 : ∀ u v : H_sub, B₀ ⁅u, v⁆ =
      g (X : L) (v : L) • B₀ u - g (X : L) (u : L) • B₀ v + ⁅u, B₀ v⁆ + ⁅B₀ u, v⁆ := by
    intro u v
    have hj := lie_jacobi eb (u : L) (v : L)
    have huv : ⁅(u : L), (v : L)⁆ = ((⁅u, v⁆ : H_sub) : L) := rfl
    have heu_simp : ∀ w : H_sub, ⁅e, (w : L)⁆ = g (X : L) (w : L) • e := fun w ↦ by
      rw [heu_lie w, hA₀_eq]; simp
    rw [huv, hebu_lie ⁅u, v⁆, ← huv, (hj2 u v).1] at hj
    simp only [mul_zero, zero_smul, sub_self, zero_add] at hj
    rw [lie_comm_neg (v : L) eb, hebu_lie v, hebu_lie u] at hj
    simp only [lie_add, lie_sub, lie_neg, lie_smul] at hj
    rw [lie_comm_neg (u : L) e, lie_comm_neg (u : L) eb, lie_comm_neg (v : L) e,
      lie_comm_neg (v : L) eb, heu_simp u, heu_simp v, hebu_lie u, hebu_lie v] at hj
    refine Subtype.ext (sub_eq_zero.mp ?_)
    rw [← hj]
    push_cast
    rw [lie_comm_neg (B₀ u : L) (v : L)]
    module
  have hB₀_eq : B₀ = 0 :=
    eq_zero_of_isGSkewAdjoint_comm_eq_smul hEucl B₀ adX hB₀ (neg_ne_zero.mpr hXX_pos.ne') (by
      refine LinearMap.ext fun v ↦ ?_
      have h := hj3 X v
      rw [hBX0, zero_lie, smul_zero, zero_sub, add_zero] at h
      change B₀ ⁅X, v⁆ - ⁅X, B₀ v⁆ = (-g (X : L) (X : L)) • B₀ v; rw [h, neg_smul]; abel)
  exact ⟨hA₀_eq, hB₀_eq, hμ0, fun u v ↦ (hj2 u v).1⟩

end Para2AndJacobi

/-! ### 4. Proposition `\ref{riccia21}`: Full Ricci Formulas -/

section RicciFormulas

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- Proposition `\ref{riccia21}` (`main.tex:1562-1568, 2719-2804`): on `(L, g)` splitting
orthogonally as `H_sub ⊕ span{e, eb}` with `[e, eb] = 0`, `[e, u] = ⟨X, u⟩ e`, and
`[eb, u] = (ε * ρ * ⟨X, u⟩) e - ⟨X, u⟩ eb`, all six polarized Ricci bilinear formulas hold. -/
theorem ricciBilin_a2_formulas {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H_sub : LieSubalgebra ℝ L) (hEucl : IsEuclideanBilin (subalgebraBilin g H_sub))
    {e eb : L} {ε ρ : ℝ} {X : H_sub}
    (htop : H_sub.toSubmodule ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u : H_sub, g (u : L) e = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1)
    (heeb_lie : ⁅e, eb⁆ = 0)
    (heu_lie : ∀ u : H_sub, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e)
    (hebu_lie : ∀ u : H_sub, ⁅eb, (u : L)⁆ =
      (ε * ρ * g (X : L) (u : L)) • e - g (X : L) (u : L) • eb) :
    ricciBilin g hg.nondegenerate e e = 0 ∧
    ricciBilin g hg.nondegenerate e eb = 0 ∧
    (∀ u : H_sub, ricciBilin g hg.nondegenerate e (u : L) = 0) ∧
    (∀ u : H_sub, ricciBilin g hg.nondegenerate eb (u : L) = 0) ∧
    ricciBilin g hg.nondegenerate eb eb = ε * ρ *
      (2 * g (X : L) (X : L) +
        LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub)) ∧
    (∀ u v : H_sub, ricciBilin g hg.nondegenerate (u : L) (v : L) =
      ricciBilin (subalgebraBilin g H_sub) hEucl.nondegenerate u v) := by
  have hsymm := hg.symm; have hnd := hg.nondegenerate; have hndH := hEucl.nondegenerate
  have hpos := a2_pos hg htop (fun u hu ↦ horth ⟨u, hu⟩) hee heb heeb
  obtain ⟨bH, hbH⟩ := hEucl.exists_orthonormal_basis
  obtain ⟨htrL, htrH⟩ := a2_subalgebra_trace hg H_sub htop horth hee heb heeb bH hbH
  have hebe : g eb e = 1 := (hsymm.eq eb e).trans heeb
  have hebe_lie : ⁅eb, e⁆ = 0 := by rw [lie_comm_neg eb e, heeb_lie, neg_zero]
  have horth' : ∀ u : H_sub, g e (u : L) = 0 ∧ g eb (u : L) = 0 := fun u ↦
    ⟨(hsymm.eq e u).trans (horth u).1, (hsymm.eq eb u).trans (horth u).2⟩
  have eqL := fun {p q : L} ↦ a2_eq_of_pairings hsymm hpos htop
    (fun u hu ↦ horth ⟨u, hu⟩) hee heb heeb (x := p) (y := q)
  let H₀ := meanCurvVec (subalgebraBilin g H_sub) hndH
  have hmean : meanCurvVec g hnd = (H₀ : L) := eqL
    (by rw [apply_meanCurvVec, htrL]; simp [heeb_lie, heu_lie, (horth H₀).1, (horth' _).1])
    (by rw [apply_meanCurvVec, htrL]; simp [hebe_lie, hebu_lie, (horth H₀).2, (horth' _).1,
      (horth' _).2])
    (fun v hv ↦ by
      rw [apply_meanCurvVec, htrL]
      have hsum : ∑ i, g ⁅v, (bH i : L)⁆ (bH i : L) =
          LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub ⟨v, hv⟩ : H_sub →ₗ[ℝ] H_sub) :=
        (htrH (LieAlgebra.ad ℝ H_sub ⟨v, hv⟩ : H_sub →ₗ[ℝ] H_sub)).symm
      have hv_H₀ : g (H₀ : L) v =
          LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub ⟨v, hv⟩ : H_sub →ₗ[ℝ] H_sub) := by
        simpa only [subalgebraBilin_apply] using
          apply_meanCurvVec (subalgebraBilin g H_sub) hndH ⟨v, hv⟩
      simp only [LieAlgebra.ad_apply]
      rw [hv_H₀, lie_comm_neg v e, lie_comm_neg v eb, heu_lie ⟨v, hv⟩, hebu_lie ⟨v, hv⟩]
      simp only [map_neg, map_sub, map_smul, LinearMap.neg_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hee, heeb, hebe, hsum]; ring)
  have hJ_ee : adJ g hnd e e = 0 := eqL
    (by simp [apply_adJ]) (by simp [apply_adJ, heeb_lie])
    (fun v hv ↦ by simp [apply_adJ, heu_lie ⟨v, hv⟩, hee])
  have hJ_eeb : adJ g hnd e eb = -(X : L) := eqL
    (by simp [apply_adJ, hebe_lie, (horth X).1]) (by simp [apply_adJ, (horth X).2])
    (fun v hv ↦ by simp [apply_adJ, hebu_lie ⟨v, hv⟩, hee, heeb])
  have hJ_eu : ∀ u : H_sub, adJ g hnd e (u : L) = g (X : L) (u : L) • e := fun u ↦ eqL
    (by simp [apply_adJ, lie_comm_neg (u : L) e, heu_lie u, hee])
    (by simp [apply_adJ, lie_comm_neg (u : L) eb, hebu_lie u, hee, heeb])
    (fun v hv ↦ by simp [apply_adJ, (horth' ⟨⁅(u : L), v⁆, H_sub.lie_mem u.2 hv⟩).1,
      (horth' ⟨v, hv⟩).1])
  have hJ_ebe : adJ g hnd eb e = (X : L) := eqL
    (by simp [apply_adJ, (horth X).1]) (by simp [apply_adJ, heeb_lie, (horth X).2])
    (fun v hv ↦ by simp [apply_adJ, heu_lie ⟨v, hv⟩, hebe])
  have hJ_ebeb : adJ g hnd eb eb = (ε * ρ) • (X : L) := eqL
    (by simp [apply_adJ, hebe_lie, (horth X).1]) (by simp [apply_adJ, (horth X).2])
    (fun v hv ↦ by simp [apply_adJ, hebu_lie ⟨v, hv⟩, hebe, heb])
  have hJ_ebu : ∀ u : H_sub,
      adJ g hnd eb (u : L) = -(ε * ρ * g (X : L) (u : L)) • e - g (X : L) (u : L) • eb :=
    fun u ↦ eqL
      (by simp [apply_adJ, lie_comm_neg (u : L) e, heu_lie u, hebe, hee])
      (by simp [apply_adJ, lie_comm_neg (u : L) eb, hebu_lie u, hebe, heb, heeb])
      (fun v hv ↦ by simp [apply_adJ, (horth' ⟨⁅(u : L), v⁆, H_sub.lie_mem u.2 hv⟩).2,
        (horth' ⟨v, hv⟩).1, (horth' ⟨v, hv⟩).2])
  have hJ_ue : ∀ u : H_sub, adJ g hnd (u : L) e = 0 := fun u ↦ eqL
    (by simp [apply_adJ]) (by simp [apply_adJ, heeb_lie])
    (fun v hv ↦ by simp [apply_adJ, heu_lie ⟨v, hv⟩, (horth u).1])
  have hJ_ueb : ∀ u : H_sub, adJ g hnd (u : L) eb = 0 := fun u ↦ eqL
    (by simp [apply_adJ, hebe_lie]) (by simp [apply_adJ])
    (fun v hv ↦ by simp [apply_adJ, hebu_lie ⟨v, hv⟩, (horth u).1, (horth u).2])
  have hJ_uv : ∀ u v : H_sub,
      adJ g hnd (u : L) (v : L) = (adJ (subalgebraBilin g H_sub) hndH u v : L) := fun u v ↦ eqL
    (by simp [apply_adJ, lie_comm_neg (v : L) e, heu_lie v, (horth u).1,
      (horth (adJ (subalgebraBilin g H_sub) hndH u v)).1])
    (by simp [apply_adJ, lie_comm_neg (v : L) eb, hebu_lie v, (horth u).1, (horth u).2,
      (horth (adJ (subalgebraBilin g H_sub) hndH u v)).2])
    (fun w hw ↦ by
      have hJ := apply_adJ (subalgebraBilin g H_sub) hndH u v ⟨w, hw⟩
      simp only [subalgebraBilin_apply] at hJ; simp [apply_adJ, hJ])
  have hsum_XX : ∑ i, g (X : L) (bH i : L) * g (X : L) (bH i : L) = g (X : L) (X : L) := by
    simpa only [subalgebraBilin_apply] using
      sum_onb_mul_eq (gH := subalgebraBilin g H_sub) hEucl.symm bH hbH X X
  have hskJe := (isGSkewAdjoint_iff g (adJ g hnd e)).mp (isGSkewAdjoint_adJ hsymm hnd e)
  have hskJeb := (isGSkewAdjoint_iff g (adJ g hnd eb)).mp (isGSkewAdjoint_adJ hsymm hnd eb)
  have hric_ee : ricciBilin g hnd e e = 0 := by
    have htrJ : LinearMap.trace ℝ L ((adJ g hnd e).comp (adJ g hnd e)) = 0 := by
      rw [htrL]
      have ht1 : ∑ i, g (adJ g hnd e (adJ g hnd e (bH i : L))) (bH i : L) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hskJe, hJ_eu (bH i)]; simp [hee]
      have ht2 : g (adJ g hnd e (adJ g hnd e eb)) e = 0 := by
        rw [hskJe, hJ_ee, map_zero, neg_zero]
      simp only [LinearMap.comp_apply, hJ_ee, map_zero, LinearMap.zero_apply, ht1, ht2, add_zero]
    rw [ricciBilin_eq_trace_formula hsymm hnd e e, htrJ, htrL, htrL]
    simp [LinearMap.comp_apply, LieAlgebra.ad_apply, apply_gAdjoint, heeb_lie, heu_lie, hee,
      hmean, lie_comm_neg (H₀ : L) e]
  have hric_eeb : ricciBilin g hnd e eb = 0 := by
    have h1 : LinearMap.trace ℝ L ((LieAlgebra.ad ℝ L e : L →ₗ[ℝ] L).comp
        (LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L)) = 0 := by
      rw [htrL]; simp [hebe_lie, hebu_lie, heeb_lie]
    have h2 : LinearMap.trace ℝ L ((gAdjoint g hnd (LieAlgebra.ad ℝ L e : L →ₗ[ℝ] L)).comp
        (LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L)) = -g (X : L) (X : L) := by
      rw [htrL]
      have hs : ∑ i, g ⁅eb, (bH i : L)⁆ ⁅e, (bH i : L)⁆ = -g (X : L) (X : L) := by
        simp_rw [show ∀ i, g ⁅eb, (bH i : L)⁆ ⁅e, (bH i : L)⁆ =
            -(g (X : L) (bH i : L) * g (X : L) (bH i : L)) from fun i ↦ by
          rw [hebu_lie (bH i), heu_lie (bH i)]; simp [hee, hebe],
          Finset.sum_neg_distrib, hsum_XX]
      simp [LinearMap.comp_apply, apply_gAdjoint, LieAlgebra.ad_apply, hebe_lie, hs]
    have h3 :
        LinearMap.trace ℝ L ((adJ g hnd e).comp (adJ g hnd eb)) = 2 * g (X : L) (X : L) := by
      rw [htrL]
      have ht1 : g (adJ g hnd e (adJ g hnd eb e)) eb = g (X : L) (X : L) := by
        rw [hskJe, hJ_ebe, hJ_eeb]; simp
      have ht2 : g (adJ g hnd e (adJ g hnd eb eb)) e = 0 := by
        rw [hskJe, hJ_ee, map_zero, neg_zero]
      have ht3 :
          ∑ i, g (adJ g hnd e (adJ g hnd eb (bH i : L))) (bH i : L) = g (X : L) (X : L) := by
        simp_rw [show ∀ i, g (adJ g hnd e (adJ g hnd eb (bH i : L))) (bH i : L) =
            g (X : L) (bH i : L) * g (X : L) (bH i : L) from fun i ↦ by
          rw [hskJe, hJ_ebu (bH i), hJ_eu (bH i)]; simp [hee, hebe], hsum_XX]
      simp only [LinearMap.comp_apply, ht1, ht2, ht3, add_zero]; ring
    have h4 : g ⁅meanCurvVec g hnd, e⁆ eb + g ⁅meanCurvVec g hnd, eb⁆ e = 0 := by
      rw [hmean, lie_comm_neg (H₀ : L) e, lie_comm_neg (H₀ : L) eb, heu_lie H₀, hebu_lie H₀]
      simp [hee, heeb, hebe]
    rw [ricciBilin_eq_trace_formula hsymm hnd e eb, h1, h2, h3, h4]; ring
  have hric_eu : ∀ u : H_sub, ricciBilin g hnd e (u : L) = 0 := fun u ↦ by
    rw [ricciBilin_eq_trace_formula hsymm hnd e (u : L), htrL, htrL, htrL]
    have h1 : ∀ i, g ⁅e, ⁅(u : L), (bH i : L)⁆⁆ (bH i : L) = 0 := fun i ↦ by
      rw [show ⁅(u : L), (bH i : L)⁆ = ((⁅u, bH i⁆ : H_sub) : L) from rfl, heu_lie ⁅u, bH i⁆]
      simp [(horth' (bH i)).1]
    have h2 : ∀ i, g ⁅(u : L), (bH i : L)⁆ ⁅e, (bH i : L)⁆ = 0 := fun i ↦ by
      rw [heu_lie (bH i)]; simp [(horth ⟨_, H_sub.lie_mem u.2 (bH i).2⟩).1]
    have h3 : ∀ i, g (adJ g hnd e (adJ g hnd (u : L) (bH i : L))) (bH i : L) = 0 := fun i ↦ by
      rw [hskJe, hJ_uv u (bH i), hJ_eu (bH i)]; simp [(horth _).1]
    have h4 : g (adJ g hnd e (adJ g hnd (u : L) e)) eb = 0 := by simp [hJ_ue u]
    have h5 : g (adJ g hnd e (adJ g hnd (u : L) eb)) e = 0 := by simp [hJ_ueb u]
    have h6 : g ⁅e, ⁅(u : L), eb⁆⁆ e = 0 := by
      rw [lie_comm_neg (u : L) eb, hebu_lie u]; simp [lie_self, heeb_lie]
    have h7 : g ⁅meanCurvVec g hnd, e⁆ (u : L) + g ⁅meanCurvVec g hnd, (u : L)⁆ e = 0 := by
      rw [hmean, lie_comm_neg (H₀ : L) e, heu_lie H₀]
      simp [(horth' u).1, (horth ⟨_, H_sub.lie_mem H₀.2 u.2⟩).1]
    simp [LinearMap.comp_apply, LieAlgebra.ad_apply, apply_gAdjoint, lie_comm_neg (u : L) e,
      heu_lie u, heeb_lie, h1, h2, h3, h4, h5, h6, h7]
  have hric_ebu : ∀ u : H_sub, ricciBilin g hnd eb (u : L) = 0 := fun u ↦ by
    rw [ricciBilin_eq_trace_formula hsymm hnd eb (u : L), htrL, htrL, htrL]
    have h1 : ∀ i, g ⁅eb, ⁅(u : L), (bH i : L)⁆⁆ (bH i : L) = 0 := fun i ↦ by
      rw [show ⁅(u : L), (bH i : L)⁆ = ((⁅u, bH i⁆ : H_sub) : L) from rfl, hebu_lie ⁅u, bH i⁆]
      simp [(horth' (bH i)).1, (horth' (bH i)).2]
    have h2 : ∀ i, g ⁅(u : L), (bH i : L)⁆ ⁅eb, (bH i : L)⁆ = 0 := fun i ↦ by
      rw [hebu_lie (bH i)]
      simp [(horth ⟨_, H_sub.lie_mem u.2 (bH i).2⟩).1,
        (horth ⟨_, H_sub.lie_mem u.2 (bH i).2⟩).2]
    have h3 : ∀ i, g (adJ g hnd eb (adJ g hnd (u : L) (bH i : L))) (bH i : L) = 0 := fun i ↦ by
      rw [hskJeb, hJ_uv u (bH i), hJ_ebu (bH i)]; simp [(horth _).1, (horth _).2]
    have h4 : g (adJ g hnd eb (adJ g hnd (u : L) e)) eb = 0 := by simp [hJ_ue u]
    have h5 : g (adJ g hnd eb (adJ g hnd (u : L) eb)) e = 0 := by simp [hJ_ueb u]
    have h6 : g ⁅eb, ⁅(u : L), eb⁆⁆ e = 0 := by
      rw [lie_comm_neg (u : L) eb, hebu_lie u]; simp [lie_self, hebe_lie]
    have h7 : g ⁅meanCurvVec g hnd, eb⁆ (u : L) + g ⁅meanCurvVec g hnd, (u : L)⁆ eb = 0 := by
      rw [hmean, lie_comm_neg (H₀ : L) eb, hebu_lie H₀]
      simp [(horth' u).1, (horth' u).2, (horth ⟨_, H_sub.lie_mem H₀.2 u.2⟩).2]
    simp [LinearMap.comp_apply, LieAlgebra.ad_apply, apply_gAdjoint, lie_comm_neg (u : L) e,
      heu_lie u, hebe_lie, h1, h2, h3, h4, h5, h6, h7]
  have hric_ebeb : ricciBilin g hnd eb eb = ε * ρ *
      (2 * g (X : L) (X : L) +
        LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub)) :=
    ricciBilin_a2_eb_eb_aux hg H_sub (μ := 0) (c := ε * ρ) (A₀ := 0) (B₀ := 0)
      htop horth hee heb heeb (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (by simp [heeb_lie]) (fun u ↦ by simp [heu_lie u]) (fun u ↦ by simp [hebu_lie u])
  have hric_uv : ∀ u v : H_sub, ricciBilin g hnd (u : L) (v : L) =
      ricciBilin (subalgebraBilin g H_sub) hndH u v := fun u v ↦ by
    have hskJu :=
      (isGSkewAdjoint_iff g (adJ g hnd (u : L))).mp (isGSkewAdjoint_adJ hsymm hnd (u : L))
    have hskJuH := (isGSkewAdjoint_iff (subalgebraBilin g H_sub)
      (adJ (subalgebraBilin g H_sub) hndH u)).mp (isGSkewAdjoint_adJ hEucl.symm hndH u)
    have htr1 : LinearMap.trace ℝ L ((LieAlgebra.ad ℝ L (u : L) : L →ₗ[ℝ] L).comp
        (LieAlgebra.ad ℝ L (v : L) : L →ₗ[ℝ] L)) =
        2 * (g (X : L) (u : L) * g (X : L) (v : L)) +
          LinearMap.trace ℝ H_sub ((LieAlgebra.ad ℝ H_sub u : H_sub →ₗ[ℝ] H_sub).comp
            (LieAlgebra.ad ℝ H_sub v : H_sub →ₗ[ℝ] H_sub)) := by
      rw [htrL, htrH ((LieAlgebra.ad ℝ H_sub u : H_sub →ₗ[ℝ] H_sub).comp
        (LieAlgebra.ad ℝ H_sub v : H_sub →ₗ[ℝ] H_sub))]
      simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, lie_comm_neg (u : L) e,
        lie_comm_neg (v : L) e, lie_comm_neg (u : L) eb, lie_comm_neg (v : L) eb,
        heu_lie u, heu_lie v, hebu_lie u, hebu_lie v,
        map_neg, map_sub, map_smul, LinearMap.neg_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hee, heeb, hebe]
      have hsum : ∑ i, g ⁅(u : L), ⁅(v : L), (bH i : L)⁆⁆ (bH i : L) =
          ∑ i, g ((⁅u, ⁅v, bH i⁆⁆ : H_sub) : L) (bH i : L) := rfl
      rw [hsum]; ring
    have htr2 : LinearMap.trace ℝ L
        ((gAdjoint g hnd (LieAlgebra.ad ℝ L (u : L) : L →ₗ[ℝ] L)).comp
          (LieAlgebra.ad ℝ L (v : L) : L →ₗ[ℝ] L)) =
        -2 * (g (X : L) (u : L) * g (X : L) (v : L)) +
          LinearMap.trace ℝ H_sub
            ((gAdjoint (subalgebraBilin g H_sub) hndH
              (LieAlgebra.ad ℝ H_sub u : H_sub →ₗ[ℝ] H_sub)).comp
              (LieAlgebra.ad ℝ H_sub v : H_sub →ₗ[ℝ] H_sub)) := by
      rw [htrL, htrH ((gAdjoint (subalgebraBilin g H_sub) hndH
        (LieAlgebra.ad ℝ H_sub u : H_sub →ₗ[ℝ] H_sub)).comp
        (LieAlgebra.ad ℝ H_sub v : H_sub →ₗ[ℝ] H_sub))]
      simp only [LinearMap.comp_apply, apply_gAdjoint, LieAlgebra.ad_apply,
        lie_comm_neg (u : L) e, lie_comm_neg (v : L) e, lie_comm_neg (u : L) eb,
        lie_comm_neg (v : L) eb, heu_lie u, heu_lie v, hebu_lie u, hebu_lie v,
        map_neg, map_sub, map_smul, LinearMap.neg_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hee, heeb, hebe]
      have hsum : ∑ i, g ⁅(v : L), (bH i : L)⁆ ⁅(u : L), (bH i : L)⁆ =
          ∑ i, g ((gAdjoint (subalgebraBilin g H_sub) hndH
            (LieAlgebra.ad ℝ H_sub u : H_sub →ₗ[ℝ] H_sub) ⁅v, bH i⁆ : H_sub) : L) (bH i : L) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← subalgebraBilin_apply g H_sub, apply_gAdjoint, LieAlgebra.ad_apply,
            subalgebraBilin_apply]
          rfl
      rw [hsum]; ring
    have htrJ : LinearMap.trace ℝ L ((adJ g hnd (u : L)).comp (adJ g hnd (v : L))) =
        LinearMap.trace ℝ H_sub
          ((adJ (subalgebraBilin g H_sub) hndH u).comp
            (adJ (subalgebraBilin g H_sub) hndH v)) := by
      rw [htrL, htrH ((adJ (subalgebraBilin g H_sub) hndH u).comp
        (adJ (subalgebraBilin g H_sub) hndH v))]
      have ht1 : g (adJ g hnd (u : L) (adJ g hnd (v : L) e)) eb = 0 := by simp [hJ_ue v]
      have ht2 : g (adJ g hnd (u : L) (adJ g hnd (v : L) eb)) e = 0 := by simp [hJ_ueb v]
      have ht3 : ∑ i, g (adJ g hnd (u : L) (adJ g hnd (v : L) (bH i : L))) (bH i : L) =
          ∑ i, g ((adJ (subalgebraBilin g H_sub) hndH u
            (adJ (subalgebraBilin g H_sub) hndH v (bH i)) : H_sub) : L) (bH i : L) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [hskJu, hJ_uv v (bH i), hJ_uv u (bH i), ← subalgebraBilin_apply g H_sub, ← hskJuH,
            subalgebraBilin_apply]
      simp only [LinearMap.comp_apply, ht1, ht2, ht3, add_zero, zero_add]
    have hm : g ⁅meanCurvVec g hnd, (u : L)⁆ (v : L) +
          g ⁅meanCurvVec g hnd, (v : L)⁆ (u : L) =
        subalgebraBilin g H_sub ⁅H₀, u⁆ v + subalgebraBilin g H_sub ⁅H₀, v⁆ u := by
      rw [hmean, subalgebraBilin_apply, subalgebraBilin_apply]; rfl
    rw [ricciBilin_eq_trace_formula hsymm hnd (u : L) (v : L),
      ricciBilin_eq_trace_formula hEucl.symm hndH u v, htr1, htr2, htrJ, hm]; ring
  exact ⟨hric_ee, hric_eeb, hric_eu, hric_ebu, hric_ebeb, hric_uv⟩

end RicciFormulas

/-! ### 5. Theorem `\ref{mainbisa2}`: Harmonic Curvature Characterization (`{n, a2, α}`) -/

section ClassificationA2

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- **Theorem `\ref{mainbisa2}` (`main.tex:1446-1450, 1571-1580`)**, generalized to
`ε = 1 ∨ ε = -1`: let `(L, g)` be a Lorentzian Lie algebra whose Ricci operator has type
`{n, a2}` with unique spatial eigenvalue `α ≠ a` (`Ric|_H = α id_H`, `Ric e = a e`,
`Ric eb = ε e + a eb`). Then `(L, g)` has harmonic curvature iff `a = 0`, `α < 0`, `H` is an
`α`-Einstein Euclidean Lie subalgebra,
`span{e, eb}` is an abelian ideal, and there exists `0 ≠ X ∈ H ∩ [H, H]⊥` such that
`[e, u] = [eb, u] = 0` on `H ∩ X⊥`, `[e, X] = g X X • e`,
`[eb, X] = -g X X • ((2 * ε / α) • e + eb)`, and `α = -4 * g X X - 2 * tr(ad_X^H)`. Moreover,
whenever `(L, g)` has harmonic curvature, `(L, g)` is **not** Ricci-parallel. -/
theorem hasHarmonicCurvature_a2Signed_singleEigenvalue_iff {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {H : Submodule ℝ L} {e eb : L} {α a ε : ℝ}
    (hαa : α ≠ a) (hε : ε = 1 ∨ ε = -1)
    (htop : H ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u ∈ H, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1)
    (hRicH : ∀ u ∈ H, ricciOp g hg.nondegenerate u = α • u)
    (hRice : ricciOp g hg.nondegenerate e = a • e)
    (hRiceb : ricciOp g hg.nondegenerate eb = ε • e + a • eb) :
    (HasHarmonicCurvature g hg.nondegenerate ↔
      a = 0 ∧ α < 0 ∧
      ∃ (H_sub : LieSubalgebra ℝ L) (hEuc : IsEuclideanBilin (subalgebraBilin g H_sub)),
        H_sub.toSubmodule = H ∧
        IsEinsteinLieAlgebra (subalgebraBilin g H_sub) hEuc.nondegenerate α ∧
        (⁅e, eb⁆ = 0 ∧
          ∀ z : L, ⁅e, z⁆ ∈ Submodule.span ℝ {e, eb} ∧ ⁅eb, z⁆ ∈ Submodule.span ℝ {e, eb}) ∧
        ∃ X : H_sub, X ≠ 0 ∧ (∀ u v : H_sub, g (X : L) ⁅(u : L), (v : L)⁆ = 0) ∧
          (∀ u : H_sub, g (X : L) (u : L) = 0 → ⁅e, (u : L)⁆ = 0 ∧ ⁅eb, (u : L)⁆ = 0) ∧
          ⁅e, (X : L)⁆ = g (X : L) (X : L) • e ∧
          ⁅eb, (X : L)⁆ = -g (X : L) (X : L) • ((2 * ε / α) • e + eb) ∧
          α = -4 * g (X : L) (X : L) -
            2 * LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub)) ∧
    (HasHarmonicCurvature g hg.nondegenerate → ¬ IsRicciParallel g hg.nondegenerate) := by
  have hsymm := hg.symm; have hnd := hg.nondegenerate
  have hdec : IsA2SignedEigenspaceDecomp g (ricciOp g hnd) (fun _ : Unit ↦ H) e eb
      (fun _ : Unit ↦ α) a ε :=
    (isA2SignedEigenspaceDecomp_iff g (ricciOp g hnd) _ e eb _ a ε).mpr
      ⟨isGSelfAdjoint_ricciOp hsymm hnd, hε, Function.injective_of_subsingleton _,
        by simpa using htop, fun _ ↦ horth, hee, heb, heeb, fun _ ↦ hRicH, hRice, hRiceb⟩
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hiff : HasHarmonicCurvature g hnd ↔
      a = 0 ∧ α < 0 ∧
      ∃ (H_sub : LieSubalgebra ℝ L) (hEuc : IsEuclideanBilin (subalgebraBilin g H_sub)),
        H_sub.toSubmodule = H ∧
        IsEinsteinLieAlgebra (subalgebraBilin g H_sub) hEuc.nondegenerate α ∧
        (⁅e, eb⁆ = 0 ∧
          ∀ z : L, ⁅e, z⁆ ∈ Submodule.span ℝ {e, eb} ∧ ⁅eb, z⁆ ∈ Submodule.span ℝ {e, eb}) ∧
        ∃ X : H_sub, X ≠ 0 ∧ (∀ u v : H_sub, g (X : L) ⁅(u : L), (v : L)⁆ = 0) ∧
          (∀ u : H_sub, g (X : L) (u : L) = 0 → ⁅e, (u : L)⁆ = 0 ∧ ⁅eb, (u : L)⁆ = 0) ∧
          ⁅e, (X : L)⁆ = g (X : L) (X : L) • e ∧
          ⁅eb, (X : L)⁆ = -g (X : L) (X : L) • ((2 * ε / α) • e + eb) ∧
          α = -4 * g (X : L) (X : L) -
            2 * LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub) := by
    refine ⟨fun hHarm ↦ ?_, fun ⟨ha0, hαneg, H_sub, hEuc, hHeq, _, ⟨heeb0, _⟩, X, hXne, _,
        horthX, heX, hebX, _⟩ ↦ ?_⟩
    · have hCod : IsCodazziOp g hnd (ricciOp g hnd) := (hasHarmonicCurvature_iff g hnd).mp hHarm
      obtain ⟨H_sub, μ, X, A₀, B₀, hHeq, hA₀, hB₀, heeb_lie, heu_lie, hebu_lie⟩ :=
        codazzi_a2Signed_single_bracket_form hg hαa hε htop horth hee heb heeb
          hRicH hRice hRiceb hCod
      have htop_sub : H_sub.toSubmodule ⊔ Submodule.span ℝ {e, eb} = ⊤ := hHeq.symm ▸ htop
      have horth_sub : ∀ u : H_sub, g (u : L) e = 0 ∧ g (u : L) eb = 0 := fun u ↦
        horth u (hHeq ▸ u.2)
      have hric_eb : ricciBilin g hnd eb eb = ε := by
        rw [← apply_ricciOp, hRiceb]; simp [heeb, heb]
      have hXne : X ≠ 0 := (ricciBilin_a2_eb_eb hg H_sub hε htop_sub horth_sub hee heb heeb
        hA₀ hB₀ heeb_lie heu_lie hebu_lie).2 hric_eb
      obtain ⟨rfl, rfl, rfl, hXcomm⟩ := jacobi_a2_vanishing hg H_sub hXne htop_sub horth_sub
        hee heb heeb hA₀ hB₀ heeb_lie heu_lie hebu_lie
      have heeb0 : ⁅e, eb⁆ = 0 := by simpa using heeb_lie
      have heu0 : ∀ u : H_sub, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e := fun u ↦ by
        simpa using heu_lie u
      have hebu0 : ∀ u : H_sub, ⁅eb, (u : L)⁆ =
          (ε * (2 / (a - α)) * g (X : L) (u : L)) • e - g (X : L) (u : L) • eb := fun u ↦ by
        simpa using hebu_lie u
      have hpos := a2_pos hg htop horth hee heb heeb
      have hEucl := isEuclideanBilin_subalgebraBilin hsymm H_sub fun u hu hne ↦
        hpos u (hHeq ▸ hu) hne
      obtain ⟨_, hric_eeb, _, _, hric_ebeb, hric_uv⟩ := ricciBilin_a2_formulas hg H_sub hEucl
        htop_sub horth_sub hee heb heeb heeb0 heu0 hebu0
      have ha0 : a = 0 := by
        have h1 : ricciBilin g hnd e eb = a := by rw [← apply_ricciOp, hRice]; simp [heeb]
        exact h1.symm.trans hric_eeb
      have hα0 : α ≠ 0 := ha0 ▸ hαa
      have hα_eq : α = -4 * g (X : L) (X : L) -
          2 * LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub) := by
        rw [hric_eb, ha0] at hric_ebeb
        have h1 : ε = ε * (2 / (0 - α)) *
            (2 * g (X : L) (X : L) +
              LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub)) := by
          simpa [mul_assoc] using hric_ebeb
        have h2 : 1 = (2 / (0 - α)) *
            (2 * g (X : L) (X : L) +
              LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub)) :=
          mul_left_cancel₀ hε0 (by simpa [mul_one, mul_assoc] using h1)
        have h3 : α * 1 = α * ((2 / (0 - α)) *
            (2 * g (X : L) (X : L) +
              LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub))) :=
          congrArg (α * ·) h2
        field_simp at h3; linarith
      have hEin : IsEinsteinLieAlgebra (subalgebraBilin g H_sub) hEucl.nondegenerate α := by
        rw [isEinsteinLieAlgebra_iff_ricciBilin]
        intro u v; rw [← hric_uv u v, ← apply_ricciOp, hRicH (u : L) (hHeq ▸ u.2)]
        simp [subalgebraBilin_apply]
      have hXX_pos : 0 < g (X : L) (X : L) := by
        simpa only [subalgebraBilin_apply] using hEucl.pos hXne
      have hαneg : α < 0 := by
        rcases lt_trichotomy α 0 with hlt | rfl | hgt
        · exact hlt
        · exact absurd rfl hα0
        · have htr0 := trace_ad_eq_zero_of_isEuclideanBilin_of_isEinstein_pos hEucl hEin hgt X
          rw [htr0, mul_zero, sub_zero] at hα_eq
          linarith
      have hideal : ∀ z : L,
          ⁅e, z⁆ ∈ Submodule.span ℝ {e, eb} ∧ ⁅eb, z⁆ ∈ Submodule.span ℝ {e, eb} := fun z ↦ by
        obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (htop_sub ▸ Submodule.mem_top : z ∈ _)
        obtain ⟨c1, c2, rfl⟩ := Submodule.mem_span_pair.mp hw
        have he_mem : e ∈ Submodule.span ℝ {e, eb} := Submodule.subset_span (by simp)
        have heb_mem : eb ∈ Submodule.span ℝ {e, eb} := Submodule.subset_span (by simp)
        have hu1 : ⁅e, u⁆ ∈ Submodule.span ℝ {e, eb} := by
          rw [heu0 ⟨u, hu⟩]; exact Submodule.smul_mem _ _ he_mem
        have hu2 : ⁅eb, u⁆ ∈ Submodule.span ℝ {e, eb} := by
          rw [hebu0 ⟨u, hu⟩]
          exact Submodule.sub_mem _
            (Submodule.smul_mem _ _ he_mem) (Submodule.smul_mem _ _ heb_mem)
        have hebe0 : ⁅eb, e⁆ = 0 := by rw [lie_comm_neg eb e, heeb0, neg_zero]
        simp only [lie_add, lie_smul, lie_self, smul_zero, heeb0, hebe0, add_zero]
        exact ⟨hu1, hu2⟩
      refine ⟨ha0, hαneg, H_sub, hEucl, hHeq, hEin, ⟨heeb0, hideal⟩, X, hXne, hXcomm,
        fun u hu ↦ ⟨by simp [heu0 u, hu], by simp [hebu0 u, hu]⟩, heu0 X, ?_, hα_eq⟩
      rw [hebu0 X, ha0]; module
    · have hXX_pos : 0 < g (X : L) (X : L) := by
        simpa only [subalgebraBilin_apply] using hEuc.pos hXne
      have heu_sol : ∀ u : H_sub, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e := fun u ↦ by
        let t := g (X : L) (u : L) / g (X : L) (X : L)
        let u' : H_sub := u - t • X
        have hu'_coe : (u' : L) = (u : L) - t • (X : L) := rfl
        have hu'_orth : g (X : L) (u' : L) = 0 := by
          rw [hu'_coe, map_sub, map_smul, smul_eq_mul]
          dsimp only [t]; field_simp [hXX_pos.ne']; ring
        have hu'_lie := (horthX u' hu'_orth).1
        have hdecomp : (u : L) = t • (X : L) + (u' : L) := by rw [hu'_coe]; abel
        conv_lhs => rw [hdecomp]
        rw [lie_add, lie_smul, heX, hu'_lie, add_zero, smul_smul]
        congr 1; dsimp only [t]; field_simp [hXX_pos.ne']
      have hebu_sol : ∀ u : H_sub,
          ⁅eb, (u : L)⁆ = -g (X : L) (u : L) • ((2 * ε / α) • e + eb) := fun u ↦ by
        let t := g (X : L) (u : L) / g (X : L) (X : L)
        let u' : H_sub := u - t • X
        have hu'_coe : (u' : L) = (u : L) - t • (X : L) := rfl
        have hu'_orth : g (X : L) (u' : L) = 0 := by
          rw [hu'_coe, map_sub, map_smul, smul_eq_mul]
          dsimp only [t]; field_simp [hXX_pos.ne']; ring
        have hu'_lie := (horthX u' hu'_orth).2
        have hdecomp : (u : L) = t • (X : L) + (u' : L) := by rw [hu'_coe]; abel
        conv_lhs => rw [hdecomp]
        rw [lie_add, lie_smul, hebX, hu'_lie, add_zero, smul_smul]
        congr 1; dsimp only [t]; field_simp [hXX_pos.ne']
      have hmem : ∀ {w : L}, w ∈ H → w ∈ H_sub := fun {w} hw ↦ by
        rwa [← LieSubalgebra.mem_toSubmodule, hHeq]
      rw [hasHarmonicCurvature_iff, isCodazziOp_a2Signed_single_iff hg hαa hdec]
      refine ⟨by simp [heeb0], fun u hu v hv ↦ hHeq ▸ H_sub.lie_mem (hmem hu) (hmem hv),
        fun u hu v hv ↦ ?_, fun u hu ↦ ?_⟩
      · let u' : H_sub := ⟨u, hmem hu⟩; let v' : H_sub := ⟨v, hmem hv⟩
        rw [heu_sol u', heu_sol v', hebu_sol u', hebu_sol v']
        simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
          hsymm.eq e v, hsymm.eq eb v, hsymm.eq e u, hsymm.eq eb u,
          (horth v hv).1, (horth v hv).2, (horth u hu).1, (horth u hu).2]; norm_num
      · let u' : H_sub := ⟨u, hmem hu⟩
        have h1 : g ⁅e, u⁆ e = 0 := by rw [heu_sol u']; simp [hee]
        have h2 : g ⁅e, eb⁆ u = 0 := by simp [heeb0]
        have h3 : g ⁅u, eb⁆ e = -g ⁅u, e⁆ eb := by
          rw [lie_comm_neg u eb, lie_comm_neg u e, hebu_sol u', heu_sol u']
          simp [hee, (hsymm.eq eb e).trans heeb, heeb]
        have h4 : g ⁅eb, u⁆ eb = (2 * ε / (a - α)) * g ⁅e, u⁆ eb := by
          rw [hebu_sol u', heu_sol u', ha0]
          simp [heeb, heb]; ring
        exact ⟨h1, h2, h3, h4⟩
  refine ⟨hiff, fun hHarm hPar ↦ ?_⟩
  obtain ⟨ha0, _, H_sub, hEuc, _, _, ⟨heeb0, _⟩, X, hXne, _, _, heX, hebX, _⟩ := hiff.mp hHarm
  have hXX_pos : 0 < g (X : L) (X : L) := by
    simpa only [subalgebraBilin_apply] using hEuc.pos hXne
  have hpar := (isRicciParallel_iff_bilin hsymm hnd).mp hPar (X : L) eb eb
  have hsym_par : 2 * g (leviCivita g hnd (X : L) eb) (ricciOp g hnd eb) = 0 := by
    rw [ricciBilin_comm hsymm hnd eb (leviCivita g hnd (X : L) eb)] at hpar
    rw [hsymm.eq _ (ricciOp g hnd eb), apply_ricciOp,
      ricciBilin_comm hsymm hnd eb (leviCivita g hnd (X : L) eb)]
    linarith [hpar]
  have hlc : 2 * g (leviCivita g hnd (X : L) eb) e = 2 * g (X : L) (X : L) := by
    rw [two_mul_apply_leviCivita, lie_comm_neg (X : L) eb, hebX, lie_comm_neg eb e, heeb0,
      neg_zero, heX]
    simp [hee, (hsymm.eq eb e).trans heeb, heeb]; ring
  rw [hRiceb, ha0, zero_smul, add_zero, map_smul, smul_eq_mul] at hsym_par
  have hcontr : 2 * ε * g (X : L) (X : L) = 0 := by
    calc 2 * ε * g (X : L) (X : L) = ε * (2 * g (X : L) (X : L)) := by ring
      _ = ε * (2 * g (leviCivita g hnd (X : L) eb) e) := by rw [hlc]
      _ = 2 * (ε * g (leviCivita g hnd (X : L) eb) e) := by ring
      _ = 0 := hsym_par
  exact (mul_ne_zero (mul_ne_zero two_ne_zero hε0) hXX_pos.ne') hcontr

/-- Positive-sign (`ε = 1`) specialization of
`hasHarmonicCurvature_a2Signed_singleEigenvalue_iff` (`main.tex:1446-1450, 1571-1580`). -/
theorem hasHarmonicCurvature_a2_singleEigenvalue_iff {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) {H : Submodule ℝ L} {e eb : L} {α a : ℝ}
    (hαa : α ≠ a) (htop : H ⊔ Submodule.span ℝ {e, eb} = ⊤)
    (horth : ∀ u ∈ H, g u e = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (heeb : g e eb = 1)
    (hRicH : ∀ u ∈ H, ricciOp g hg.nondegenerate u = α • u)
    (hRice : ricciOp g hg.nondegenerate e = a • e)
    (hRiceb : ricciOp g hg.nondegenerate eb = e + a • eb) :
    (HasHarmonicCurvature g hg.nondegenerate ↔
      a = 0 ∧ α < 0 ∧
      ∃ (H_sub : LieSubalgebra ℝ L) (hEuc : IsEuclideanBilin (subalgebraBilin g H_sub)),
        H_sub.toSubmodule = H ∧
        IsEinsteinLieAlgebra (subalgebraBilin g H_sub) hEuc.nondegenerate α ∧
        (⁅e, eb⁆ = 0 ∧
          ∀ z : L, ⁅e, z⁆ ∈ Submodule.span ℝ {e, eb} ∧ ⁅eb, z⁆ ∈ Submodule.span ℝ {e, eb}) ∧
        ∃ X : H_sub, X ≠ 0 ∧ (∀ u v : H_sub, g (X : L) ⁅(u : L), (v : L)⁆ = 0) ∧
          (∀ u : H_sub, g (X : L) (u : L) = 0 → ⁅e, (u : L)⁆ = 0 ∧ ⁅eb, (u : L)⁆ = 0) ∧
          ⁅e, (X : L)⁆ = g (X : L) (X : L) • e ∧
          ⁅eb, (X : L)⁆ = -g (X : L) (X : L) • ((2 / α) • e + eb) ∧
          α = -4 * g (X : L) (X : L) -
            2 * LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub)) ∧
    (HasHarmonicCurvature g hg.nondegenerate → ¬ IsRicciParallel g hg.nondegenerate) := by
  simpa only [one_smul, mul_one] using hasHarmonicCurvature_a2Signed_singleEigenvalue_iff
    hg hαa (Or.inl rfl) htop horth hee heb heeb hRicH hRice
    (by simpa only [one_smul] using hRiceb)

end ClassificationA2

/-! ### 6. Concrete 4D Harmonic-Curvature `{n, a2}` Witnesses (`Aff2` Extension) -/

section Witness4D

private def a2Aff2T0 : ℝ := (-1 + Real.sqrt 5) / 4

/-- Distinguished element `a2Aff2T0 • aff2E0` of `Aff2` defining the 4D `{n, a2}` witness. -/
def a2Aff2X0 : Aff2 := a2Aff2T0 • aff2E0

private theorem a2Aff2T0_eq : 4 * a2Aff2T0 ^ 2 + 2 * a2Aff2T0 = 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [a2Aff2T0]; linear_combination hsq / 4

private theorem a2Aff2T0_pos : 0 < a2Aff2T0 := by
  have hlt : (1 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  dsimp [a2Aff2T0]; linarith

private theorem aff2Bilin_a2Aff2X0_lie (u v : Aff2) : aff2Bilin a2Aff2X0 ⁅u, v⁆ = 0 := by
  simp [a2Aff2X0, aff2Bilin_apply]

/-- Carrier of the 4-dimensional Lorentzian Lie algebra `ℝ e ⊕ ℝ eb ⊕ aff(2, ℝ)` realizing
harmonic curvature of type `{n, a2}` (`a = 0`, `α = -1`) for `ε ∈ {1, -1}`. -/
@[ext]
structure A2Aff2 (_ε : ℝ) where
  /-- Coordinate along the null eigenvector `e`. -/
  ePart : ℝ
  /-- Coordinate along the generalized null vector `eb`. -/
  ebPart : ℝ
  /-- Component in `Aff2 = aff(2, ℝ)`. -/
  hPart : Aff2

instance (ε : ℝ) : AddCommGroup (A2Aff2 ε) where
  zero := ⟨0, 0, 0⟩
  add x y := ⟨x.ePart + y.ePart, x.ebPart + y.ebPart, x.hPart + y.hPart⟩
  neg x := ⟨-x.ePart, -x.ebPart, -x.hPart⟩
  sub x y := ⟨x.ePart - y.ePart, x.ebPart - y.ebPart, x.hPart - y.hPart⟩
  nsmul n x := ⟨n • x.ePart, n • x.ebPart, n • x.hPart⟩
  zsmul z x := ⟨z • x.ePart, z • x.ebPart, z • x.hPart⟩
  add_assoc _ _ _ := A2Aff2.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := A2Aff2.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := A2Aff2.ext (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel _ := A2Aff2.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := A2Aff2.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ :=
    A2Aff2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := A2Aff2.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)
  nsmul_succ n x :=
    A2Aff2.ext (succ_nsmul x.ePart n) (succ_nsmul x.ebPart n) (succ_nsmul x.hPart n)
  zsmul_zero' _ := A2Aff2.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' n x := A2Aff2.ext (SubNegMonoid.zsmul_succ' n x.ePart)
    (SubNegMonoid.zsmul_succ' n x.ebPart) (SubNegMonoid.zsmul_succ' n x.hPart)
  zsmul_neg' n x := A2Aff2.ext (SubNegMonoid.zsmul_neg' n x.ePart)
    (SubNegMonoid.zsmul_neg' n x.ebPart) (SubNegMonoid.zsmul_neg' n x.hPart)

instance (ε : ℝ) : Module ℝ (A2Aff2 ε) where
  smul r x := ⟨r • x.ePart, r • x.ebPart, r • x.hPart⟩
  one_smul _ := A2Aff2.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := A2Aff2.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := A2Aff2.ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := A2Aff2.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := A2Aff2.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := A2Aff2.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

@[simp] theorem A2Aff2.ePart_zero (ε : ℝ) : (0 : A2Aff2 ε).ePart = 0 := rfl
@[simp] theorem A2Aff2.ebPart_zero (ε : ℝ) : (0 : A2Aff2 ε).ebPart = 0 := rfl
@[simp] theorem A2Aff2.hPart_zero (ε : ℝ) : (0 : A2Aff2 ε).hPart = 0 := rfl
@[simp] theorem A2Aff2.ePart_add {ε : ℝ} (x y : A2Aff2 ε) :
    (x + y).ePart = x.ePart + y.ePart := rfl
@[simp] theorem A2Aff2.ebPart_add {ε : ℝ} (x y : A2Aff2 ε) :
    (x + y).ebPart = x.ebPart + y.ebPart := rfl
@[simp] theorem A2Aff2.hPart_add {ε : ℝ} (x y : A2Aff2 ε) :
    (x + y).hPart = x.hPart + y.hPart := rfl
@[simp] theorem A2Aff2.ePart_neg {ε : ℝ} (x : A2Aff2 ε) : (-x).ePart = -x.ePart := rfl
@[simp] theorem A2Aff2.ebPart_neg {ε : ℝ} (x : A2Aff2 ε) : (-x).ebPart = -x.ebPart := rfl
@[simp] theorem A2Aff2.hPart_neg {ε : ℝ} (x : A2Aff2 ε) : (-x).hPart = -x.hPart := rfl
@[simp] theorem A2Aff2.ePart_sub {ε : ℝ} (x y : A2Aff2 ε) :
    (x - y).ePart = x.ePart - y.ePart := rfl
@[simp] theorem A2Aff2.ebPart_sub {ε : ℝ} (x y : A2Aff2 ε) :
    (x - y).ebPart = x.ebPart - y.ebPart := rfl
@[simp] theorem A2Aff2.hPart_sub {ε : ℝ} (x y : A2Aff2 ε) :
    (x - y).hPart = x.hPart - y.hPart := rfl
@[simp] theorem A2Aff2.ePart_smul {ε : ℝ} (r : ℝ) (x : A2Aff2 ε) :
    (r • x).ePart = r • x.ePart := rfl
@[simp] theorem A2Aff2.ebPart_smul {ε : ℝ} (r : ℝ) (x : A2Aff2 ε) :
    (r • x).ebPart = r • x.ebPart := rfl
@[simp] theorem A2Aff2.hPart_smul {ε : ℝ} (r : ℝ) (x : A2Aff2 ε) :
    (r • x).hPart = r • x.hPart := rfl

private def a2Aff2LinearEquiv (ε : ℝ) : A2Aff2 ε ≃ₗ[ℝ] (ℝ × ℝ × Aff2) where
  toFun x := (x.ePart, x.ebPart, x.hPart)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance (ε : ℝ) : FiniteDimensional ℝ (A2Aff2 ε) :=
  Module.Finite.equiv (a2Aff2LinearEquiv ε).symm

/-- Dimension of `A2Aff2 ε` over `ℝ` is `4`. -/
theorem finrank_a2Aff2 (ε : ℝ) : Module.finrank ℝ (A2Aff2 ε) = 4 := by
  rw [(a2Aff2LinearEquiv ε).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self, finrank_aff2]

instance (ε : ℝ) : LieRing (A2Aff2 ε) where
  bracket x y :=
    { ePart := (x.ePart + 2 * ε * x.ebPart) * aff2Bilin a2Aff2X0 y.hPart -
        (y.ePart + 2 * ε * y.ebPart) * aff2Bilin a2Aff2X0 x.hPart
      ebPart := x.ebPart * (-aff2Bilin a2Aff2X0 y.hPart) -
        y.ebPart * (-aff2Bilin a2Aff2X0 x.hPart)
      hPart := ⁅x.hPart, y.hPart⁆ }
  add_lie x y z := by ext <;> simp <;> ring
  lie_add x y z := by ext <;> simp <;> ring
  lie_self x := by ext <;> simp
  leibniz_lie x y z := by
    refine A2Aff2.ext ?_ ?_ (leibniz_lie x.hPart y.hPart z.hPart) <;>
      (simp [aff2Bilin_a2Aff2X0_lie, -aff2Bilin_apply]; ring)

@[simp] theorem A2Aff2.ePart_lie {ε : ℝ} (x y : A2Aff2 ε) :
    ⁅x, y⁆.ePart = (x.ePart + 2 * ε * x.ebPart) * aff2Bilin a2Aff2X0 y.hPart -
      (y.ePart + 2 * ε * y.ebPart) * aff2Bilin a2Aff2X0 x.hPart := by rfl
@[simp] theorem A2Aff2.ebPart_lie {ε : ℝ} (x y : A2Aff2 ε) :
    ⁅x, y⁆.ebPart = x.ebPart * (-aff2Bilin a2Aff2X0 y.hPart) -
      y.ebPart * (-aff2Bilin a2Aff2X0 x.hPart) := by rfl
@[simp] theorem A2Aff2.hPart_lie {ε : ℝ} (x y : A2Aff2 ε) :
    ⁅x, y⁆.hPart = ⁅x.hPart, y.hPart⁆ := by rfl

instance (ε : ℝ) : LieAlgebra ℝ (A2Aff2 ε) where
  lie_smul r x y := by ext <;> simp <;> ring

/-- Lorentzian metric bilinear form `g(x, y) = x.e * y.eb + x.eb * y.e + aff2Bilin x.h y.h`
on `A2Aff2 ε`. -/
def a2Aff2Bilin (ε : ℝ) : LinearMap.BilinForm ℝ (A2Aff2 ε) :=
  LinearMap.mk₂ ℝ (fun x y ↦ x.ePart * y.ebPart + x.ebPart * y.ePart + aff2Bilin x.hPart y.hPart)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp] theorem a2Aff2Bilin_apply (ε : ℝ) (x y : A2Aff2 ε) :
    a2Aff2Bilin ε x y =
      x.ePart * y.ebPart + x.ebPart * y.ePart + aff2Bilin x.hPart y.hPart := by rfl

/-- `a2Aff2Bilin ε` is a Lorentzian bilinear form on `A2Aff2 ε`. -/
theorem isLorentzianBilin_a2Aff2Bilin (ε : ℝ) : IsLorentzianBilin (a2Aff2Bilin ε) := by
  let e : A2Aff2 ε := ⟨1, 0, 0⟩
  let eb : A2Aff2 ε := ⟨0, 1, 0⟩
  let H : Submodule ℝ (A2Aff2 ε) :=
    { carrier := { z | z.ePart = 0 ∧ z.ebPart = 0 }
      add_mem' := fun {x y} hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun r {x} hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
  refine isLorentzianBilin_of_hyperbolic_split (a2Aff2Bilin ε) ⟨fun x y ↦ by simp; ring⟩
    e eb H (by simp [e]) (by simp [eb]) (by simp [e, eb])
    (fun u hu ↦ by simp [e, hu.1, hu.2]) (fun u hu ↦ by simp [eb, hu.1, hu.2])
    (fun u hu hne ↦ by
      have hh : u.hPart ≠ 0 := fun h0 ↦ hne (A2Aff2.ext hu.1 hu.2 h0)
      simpa [hu.1, hu.2] using isEuclideanBilin_aff2Bilin.pos hh)
    (fun v ↦ ⟨v.ePart, v.ebPart, ⟨0, 0, v.hPart⟩, ⟨rfl, rfl⟩, by ext <;> simp [e, eb]⟩)

/-- **4D Witness (`dim L = 4`)** for Theorem `\ref{mainbisa2}` (`main.tex:1446-1450`): for both
`ε = 1` and `ε = -1`, `(A2Aff2 ε, a2Aff2Bilin ε)` is a 4-dimensional Lorentzian Lie algebra
whose Ricci operator has type `{n, a2}` (`a = 0`, `α = -1`, sign `ε`), with harmonic curvature
and non-parallel Ricci tensor. -/
theorem witness_harmonicA2_4d {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    let g := a2Aff2Bilin ε
    have hg : IsLorentzianBilin g := isLorentzianBilin_a2Aff2Bilin ε
    Module.finrank ℝ (A2Aff2 ε) = 4 ∧
    IsLorentzianBilin g ∧
    IsA2NormalForm g (ricciOp g hg.nondegenerate) ∧
    HasHarmonicCurvature g hg.nondegenerate ∧
    ¬ IsRicciParallel g hg.nondegenerate := by
  intro g hg
  have hsymm := hg.symm; have hnd := hg.nondegenerate
  let e : A2Aff2 ε := ⟨1, 0, 0⟩
  let eb : A2Aff2 ε := ⟨0, 1, 0⟩
  let H_sub : LieSubalgebra ℝ (A2Aff2 ε) :=
    { carrier := { z | z.ePart = 0 ∧ z.ebPart = 0 }
      add_mem' := fun {x y} hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun r {x} hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩
      lie_mem' := fun {x y} hx hy ↦ ⟨by simp [hx.1, hx.2, hy.1, hy.2],
        by simp [hx.2, hy.2]⟩ }
  have htop : H_sub.toSubmodule ⊔ Submodule.span ℝ {e, eb} = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have hv : v = ⟨0, 0, v.hPart⟩ + (v.ePart • e + v.ebPart • eb) := by ext <;> simp [e, eb]
    rw [hv]
    exact Submodule.add_mem_sup ⟨rfl, rfl⟩ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have horth : ∀ u : H_sub, g (u : A2Aff2 ε) e = 0 ∧ g (u : A2Aff2 ε) eb = 0 := fun u ↦
    ⟨by simp [g, e, u.2.1, u.2.2], by simp [g, eb, u.2.1, u.2.2]⟩
  have hee : g e e = 0 := by simp [g, e]
  have heb : g eb eb = 0 := by simp [g, eb]
  have heeb : g e eb = 1 := by simp [g, e, eb]
  have hpos := a2_pos hg htop (fun u hu ↦ horth ⟨u, hu⟩) hee heb heeb
  have hEucl := isEuclideanBilin_subalgebraBilin hsymm H_sub hpos
  let φH : Aff2 ≃ₗ⁅ℝ⁆ H_sub :=
    { toFun := fun u ↦ ⟨⟨0, 0, u⟩, rfl, rfl⟩
      invFun := fun z ↦ z.1.hPart
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Subtype.ext (A2Aff2.ext z.2.1.symm z.2.2.symm rfl)
      map_add' := fun _ _ ↦ Subtype.ext (A2Aff2.ext (by simp) (by simp) rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (A2Aff2.ext (by simp) (by simp) rfl)
      map_lie' := fun {_ _} ↦ Subtype.ext (A2Aff2.ext (by simp) (by simp) rfl) }
  have hφH_val : ∀ w : Aff2, (φH w : A2Aff2 ε) = ⟨0, 0, w⟩ := fun _ ↦ rfl
  have hφH : IsMetricLieEquiv aff2Bilin (subalgebraBilin g H_sub) φH :=
    (isMetricLieEquiv_iff _ _ _).mpr fun u v ↦ by simp [g, hφH_val]
  have hEin : IsEinsteinLieAlgebra (subalgebraBilin g H_sub) hEucl.nondegenerate (-1) :=
    (hφH.isEinsteinLieAlgebra_iff isEuclideanBilin_aff2Bilin.nondegenerate
      hEucl.nondegenerate (-1)).mp isEinsteinLieAlgebra_aff2Bilin
  let X : H_sub := φH a2Aff2X0
  have hXne : X ≠ 0 := fun h0 ↦ by
    have ht0 : a2Aff2T0 = 0 := by
      have h := congrArg (fun z : H_sub ↦ (φH.symm z).val 0) h0
      simpa [X, φH, a2Aff2X0] using h
    exact a2Aff2T0_pos.ne' ht0
  have hXg : ∀ u : H_sub, g (X : A2Aff2 ε) (u : A2Aff2 ε) = aff2Bilin a2Aff2X0 u.1.hPart :=
    fun u ↦ by simp [g, X, hφH_val, u.2.1, u.2.2]
  have heeb0 : ⁅e, eb⁆ = 0 := by ext <;> simp [e, eb]
  have heu0 : ∀ u : H_sub, ⁅e, (u : A2Aff2 ε)⁆ = g (X : A2Aff2 ε) (u : A2Aff2 ε) • e :=
    fun u ↦ by ext <;> simp [e, hXg u]
  have hebu0 : ∀ u : H_sub, ⁅eb, (u : A2Aff2 ε)⁆ =
      (ε * 2 * g (X : A2Aff2 ε) (u : A2Aff2 ε)) • e -
        g (X : A2Aff2 ε) (u : A2Aff2 ε) • eb := fun u ↦ by
    refine A2Aff2.ext ?_ (by simp [e, eb, hXg u, u.2.2]) (by simp [e, eb])
    simp [e, eb, hXg u, u.2.1, u.2.2, -mul_eq_mul_right_iff]; ring
  obtain ⟨hric_ee, hric_eeb, hric_eu, hric_ebu, hric_ebeb, hric_uv⟩ :=
    ricciBilin_a2_formulas hg H_sub hEucl htop horth hee heb heeb heeb0 heu0 hebu0
  let bH : Module.Basis (Fin 2) ℝ H_sub := aff2Basis.map φH.toLinearEquiv
  have htrX :
      LinearMap.trace ℝ H_sub (LieAlgebra.ad ℝ H_sub X : H_sub →ₗ[ℝ] H_sub) = a2Aff2T0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ bH, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have h0 : (LieAlgebra.ad ℝ H_sub X) (bH 0) = 0 := Subtype.ext (by
      change ⁅(X : A2Aff2 ε), (bH 0 : A2Aff2 ε)⁆ = 0
      ext <;> simp [X, bH, hφH_val, a2Aff2X0])
    have h1 : (LieAlgebra.ad ℝ H_sub X) (bH 1) = a2Aff2T0 • bH 1 := Subtype.ext (by
      change ⁅(X : A2Aff2 ε), (bH 1 : A2Aff2 ε)⁆ = a2Aff2T0 • (bH 1 : A2Aff2 ε)
      ext
      · simp [X, bH, hφH_val]
      · simp [X, bH, hφH_val]
      · simp [X, bH, hφH_val, a2Aff2X0, smul_lie, aff2_lie_e0_e1])
    simp [h0, h1]
  have hgXX : g (X : A2Aff2 ε) (X : A2Aff2 ε) = a2Aff2T0 ^ 2 := by
    rw [hXg X]; simp [X, hφH_val, a2Aff2X0]; ring
  have hric_eb : ricciBilin g hnd eb eb = ε := by
    rw [hric_ebeb, htrX, hgXX]
    calc ε * 2 * (2 * a2Aff2T0 ^ 2 + a2Aff2T0)
        = ε * (4 * a2Aff2T0 ^ 2 + 2 * a2Aff2T0) := by ring
      _ = ε * 1 := by rw [a2Aff2T0_eq]
      _ = ε := mul_one ε
  have eqL := fun {p q : A2Aff2 ε} ↦ a2_eq_of_pairings hsymm hpos htop
    (fun u hu ↦ horth ⟨u, hu⟩) hee heb heeb (x := p) (y := q)
  have hRice : ricciOp g hnd e = (0 : ℝ) • e := eqL
    (by simp [apply_ricciOp, hric_ee]) (by simp [apply_ricciOp, hric_eeb])
    (fun u hu ↦ by simp [apply_ricciOp, hric_eu ⟨u, hu⟩])
  have hRiceb : ricciOp g hnd eb = ε • e + (0 : ℝ) • eb := eqL
    (by simp [apply_ricciOp, ricciBilin_comm hsymm hnd eb e, hric_eeb, hee])
    (by simp [apply_ricciOp, hric_eb, heeb])
    (fun u hu ↦ by simp [apply_ricciOp, hric_ebu ⟨u, hu⟩, hsymm.eq e u, (horth ⟨u, hu⟩).1])
  have hRicH : ∀ u ∈ H_sub.toSubmodule, ricciOp g hnd u = (-1 : ℝ) • u := fun u hu ↦ eqL
    (by simp [apply_ricciOp, ricciBilin_comm hsymm hnd u e, hric_eu ⟨u, hu⟩, (horth ⟨u, hu⟩).1])
    (by simp [apply_ricciOp, ricciBilin_comm hsymm hnd u eb, hric_ebu ⟨u, hu⟩,
      (horth ⟨u, hu⟩).2])
    (fun v hv ↦ by
      rw [apply_ricciOp, hric_uv ⟨u, hu⟩ ⟨v, hv⟩,
        (isEinsteinLieAlgebra_iff_ricciBilin _ _ _).mp hEin ⟨u, hu⟩ ⟨v, hv⟩]
      simp [subalgebraBilin_apply])
  have hdim : Module.finrank ℝ (A2Aff2 ε) = 4 := finrank_a2Aff2 ε
  let u_b : Fin (Module.finrank ℝ (A2Aff2 ε) - 2) → A2Aff2 ε := fun i ↦ (bH ⟨i.val, by omega⟩ : _)
  have huu : ∀ i j, g (u_b i) (u_b j) = if i = j then 1 else 0 := fun i j ↦ by
    have hij : (i = j) ↔ (⟨i.val, by omega⟩ : Fin 2) = ⟨j.val, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [if_congr hij rfl rfl]
    rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi <;>
      rcases (by omega : j.val = 0 ∨ j.val = 1) with hj | hj <;>
      simp [u_b, hi, hj, bH, hφH_val, g]
  have hue : ∀ i, g (u_b i) e = 0 ∧ g (u_b i) eb = 0 := fun i ↦ horth (bH ⟨i.val, by omega⟩)
  have hli : LinearIndependent ℝ (Sum.elim u_b ![e, eb]) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hc
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hci : ∀ i, c (Sum.inl i) = 0 := fun i ↦ by
      have h := congrArg (fun z ↦ g z (u_b i)) hc
      simp only [map_add, map_sum, map_smul, map_zero, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, huu,
        hsymm.eq e (u_b i), hsymm.eq eb (u_b i), (hue i).1, (hue i).2,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        add_zero] at h
      exact h
    have hc0 : c (Sum.inr 0) = 0 := by
      have h := congrArg (fun z ↦ g z eb) hc
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, map_sum, map_smul,
        LinearMap.add_apply, LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, fun i ↦ (hue i).2, smul_eq_mul, mul_zero, Finset.sum_const_zero,
        LinearMap.smul_apply, heeb, mul_one, heb, add_zero, zero_add, map_zero,
        LinearMap.zero_apply] at h
      exact h
    have hc1 : c (Sum.inr 1) = 0 := by
      have h := congrArg (fun z ↦ g z e) hc
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, map_sum, map_smul,
        LinearMap.add_apply, LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, fun i ↦ (hue i).1, smul_eq_mul, mul_zero, Finset.sum_const_zero,
        LinearMap.smul_apply, hee, (hsymm.eq eb e).trans heeb, mul_one, zero_add, map_zero,
        LinearMap.zero_apply] at h
      exact h
    rintro (i | j)
    · exact hci i
    · fin_cases j <;> assumption
  have hsp : Submodule.span ℝ (Set.range (Sum.elim u_b ![e, eb])) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank hli (by simp [hdim])
  have hNorm : IsA2NormalForm g (ricciOp g hnd) :=
    ⟨by omega, u_b, e, eb, fun _ ↦ -1, 0, ε, hε, hli, hsp, huu, hue, hee, heb, heeb,
      fun i ↦ hRicH _ (bH ⟨i.val, by omega⟩).2, hRice, hRiceb⟩
  have hcl := hasHarmonicCurvature_a2Signed_singleEigenvalue_iff hg (α := -1) (a := 0) (ε := ε)
    (by norm_num) hε htop (fun u hu ↦ horth ⟨u, hu⟩) hee heb heeb hRicH hRice hRiceb
  have hideal : ∀ z : A2Aff2 ε,
      ⁅e, z⁆ ∈ Submodule.span ℝ {e, eb} ∧ ⁅eb, z⁆ ∈ Submodule.span ℝ {e, eb} := fun z ↦ by
    have hz : z = ⟨0, 0, z.hPart⟩ + z.ePart • e + z.ebPart • eb := by ext <;> simp [e, eb]
    have he_mem : e ∈ Submodule.span ℝ {e, eb} := Submodule.subset_span (by simp)
    have heb_mem : eb ∈ Submodule.span ℝ {e, eb} := Submodule.subset_span (by simp)
    have h1 : ⁅e, z⁆ = g (X : A2Aff2 ε) ⟨0, 0, z.hPart⟩ • e := by
      conv_lhs => rw [hz]
      simp only [lie_add, lie_smul, lie_self, smul_zero, heeb0, add_zero]
      exact heu0 ⟨⟨0, 0, z.hPart⟩, rfl, rfl⟩
    have hebe0 : ⁅eb, e⁆ = 0 := by rw [lie_comm_neg eb e, heeb0, neg_zero]
    have h2 : ⁅eb, z⁆ = (ε * 2 * g (X : A2Aff2 ε) ⟨0, 0, z.hPart⟩) • e -
        g (X : A2Aff2 ε) ⟨0, 0, z.hPart⟩ • eb := by
      conv_lhs => rw [hz]
      simp only [lie_add, lie_smul, lie_self, smul_zero, hebe0, add_zero]
      exact hebu0 ⟨⟨0, 0, z.hPart⟩, rfl, rfl⟩
    exact ⟨h1 ▸ Submodule.smul_mem _ _ he_mem,
      h2 ▸ Submodule.sub_mem _ (Submodule.smul_mem _ _ he_mem) (Submodule.smul_mem _ _ heb_mem)⟩
  have hHarm : HasHarmonicCurvature g hnd := hcl.1.mpr
    ⟨rfl, by norm_num, H_sub, hEucl, rfl, hEin, ⟨heeb0, hideal⟩, X, hXne,
      fun u v ↦ (hXg ⁅u, v⁆).trans (aff2Bilin_a2Aff2X0_lie u.1.hPart v.1.hPart),
      fun u hu ↦ ⟨by simp [heu0 u, hu], by simp [hebu0 u, hu]⟩,
      heu0 X, by rw [hebu0 X]; module,
      by rw [hgXX, htrX]; linarith [a2Aff2T0_eq]⟩
  exact ⟨hdim, hg, hNorm, hHarm, hcl.2 hHarm⟩

end Witness4D

end Papers.arxiv_2402_16381
