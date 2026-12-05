module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11256.EquipotentialRiemannHurwitz

import PaperLib.Topology.Homotopy.OrbitSimpleConnected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Continuum

/-!
# Topology of Equipotentials and Superlevel Domains (Lemmas 4.5 and 4.6)

Formalization of Lemma 4.5 (`\label{lem:mandel}`) and Lemma 4.6 (`\label{lem:notmandel}`) of
Broderius and Fletcher, *An analogue of Green's functions for quasiregular maps*
(`arXiv:2408.11256`), under standard Lean axioms.

## Main declarations

- `equipotentialSet_isJordanCurve_of_crit_lt`: whenever $G_{K,\theta,c}(0) < t$, $E_{K,\theta,c}(t)$
  is a single Jordan curve and $U_{K,\theta,c}(t) \cup \{\infty\}$ is simply connected.
- `lemma_mandel`, `isJordanCurve_equipotentialSet_of_mem_mandelbrotQR`,
  `isConnected_equipotentialSet_of_mem_mandelbrotQR`,
  `simplyConnectedSpace_sphericalSuperlevelSet_of_mem_mandelbrotQR`: Lemma 4.5
  (`\label{lem:mandel}`).
- `escapeExponent`, `escapeExponent_spec`, `lemma_notmandel_ge`:
  Lemma 4.6 (`\label{lem:notmandel}`) for $t \ge t_0$ (see `EquipotentialDisconnected` for
  `lemma_notmandel_lt`, covering $0 < t < t_0$ including the critical boundary $t = t_0 / 2^m$).
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric OnePoint TauCeti
open scoped BigOperators

/-! ### 1. Unified Riemann–Hurwitz Analysis of Preimage Equipotential Components -/

lemma qrGreen_iterate_qrQuad' {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (m : ℕ) (z : ℂ) :
    qrGreen K θ c ((qrQuad K θ c)^[m] z) = (2 : ℝ) ^ m * qrGreen K θ c z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', qrGreen_qrQuad hK θ c, ih, pow_succ']; ring

lemma preimage_iterate_qrQuad_finite {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (m : ℕ)
    (y : ℂ) : (((qrQuad K θ c)^[m]) ⁻¹' {y}).Finite := by
  induction m generalizing y with
  | zero => exact finite_singleton y
  | succ m ih =>
    have h1 : (qrQuad K θ c ⁻¹' {y}).Finite := by
      let u : ℂ := if y - c = 0 then 0 else Complex.exp (Complex.log (y - c) / 2)
      have hu : y - c = u * u := by
        dsimp [u]
        split_ifs with h0
        · simp [h0]
        · rw [← Complex.exp_add, add_halves, Complex.exp_log h0]
      let e_st := stretchHomeomorph (zero_lt_one.trans hK) θ
      refine ((finite_singleton (e_st.symm u)).insert (e_st.symm (-u))).subset fun z hz ↦ ?_
      rw [mem_preimage, mem_singleton_iff, qrQuad_apply, quadPoly_apply] at hz
      have hsq : (e_st z) ^ 2 = u ^ 2 := by
        change (stretchMap K θ z) ^ 2 = u ^ 2
        linear_combination hz + hu - sq u
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · right; rw [mem_singleton_iff]; exact e_st.injective (by rwa [e_st.apply_symm_apply])
      · left; exact e_st.injective (by rwa [e_st.apply_symm_apply])
    rw [Function.iterate_succ', preimage_comp]
    exact (h1.biUnion fun w _ ↦ ih w).subset fun z hz ↦ Set.mem_biUnion hz rfl

/-- Restriction of `IsLocalPowerAt` between open sets of `OnePoint ℂ`. -/
lemma isLocalPowerAt_restrict_open {U V : Set (OnePoint ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    {g : OnePoint ℂ → OnePoint ℂ} (hmaps : MapsTo g U V) {z : ↥U} {e : ℕ}
    (hg : IsLocalPowerAt g z.1 e) :
    IsLocalPowerAt (fun x : ↥U ↦ (⟨g x.1, hmaps x.2⟩ : ↥V)) z e := by
  rw [isLocalPowerAt_iff] at hg ⊢
  obtain ⟨φ, ψ, hzφ, hφ_maps, hφz, hψgz, hpow⟩ := hg
  have : Nonempty ↥U := ⟨z⟩
  have : Nonempty ↥V := ⟨⟨g z.1, hmaps z.2⟩⟩
  have hU_emb := hU.isOpenEmbedding_subtypeVal
  have hV_emb := hV.isOpenEmbedding_subtypeVal
  let iU : OpenPartialHomeomorph ↥U (OnePoint ℂ) := hU_emb.toOpenPartialHomeomorph
  let iV : OpenPartialHomeomorph ↥V (OnePoint ℂ) := hV_emb.toOpenPartialHomeomorph
  let φ' : OpenPartialHomeomorph ↥U ℂ := iU.trans φ
  let ψ' : OpenPartialHomeomorph ↥V ℂ := iV.trans ψ
  have hiU_apply : ∀ x : ↥U, iU x = x.1 := fun x ↦
    congrFun hU_emb.toOpenPartialHomeomorph_apply x
  have hiV_apply : ∀ y : ↥V, iV y = y.1 := fun y ↦
    congrFun hV_emb.toOpenPartialHomeomorph_apply y
  refine ⟨φ', ψ', ⟨trivial, by change iU z ∈ φ.source; rw [hiU_apply]; exact hzφ⟩,
    fun x hx ↦ ⟨trivial, by
      change iV ⟨g x.1, hmaps x.2⟩ ∈ ψ.source
      rw [hiV_apply]
      have hx' : iU x ∈ φ.source := hx.2
      rw [hiU_apply] at hx'
      exact hφ_maps hx'⟩,
    ?_, ?_, ?_⟩
  · change φ (iU z) = 0; rw [hiU_apply]; exact hφz
  · change ψ (iV ⟨g z.1, hmaps z.2⟩) = 0; rw [hiV_apply]; exact hψgz
  · intro u hu
    have hu_mem : u ∈ φ.target ∩ φ.symm ⁻¹' iU.target := hu
    have hiU_symm : (iU.symm (φ.symm u)).1 = φ.symm u :=
      (hiU_apply _).symm.trans (iU.right_inv hu_mem.2)
    have hiU_symm_eq : iU.symm (φ.symm u) = ⟨φ.symm u, hiU_symm ▸ (iU.symm (φ.symm u)).2⟩ :=
      Subtype.ext hiU_symm
    change ψ (iV ⟨g (iU.symm (φ.symm u)).1, hmaps (iU.symm (φ.symm u)).2⟩) = u ^ e
    rw [hiV_apply, hiU_symm_eq]
    exact hpow u hu_mem.1

private lemma isLocalPowerAt_one_comp_local {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : Y → Z} {x : X} {e : ℕ}
    (hf : IsLocalPowerAt f x e) (hg : IsLocalPowerAt g (f x) 1) :
    IsLocalPowerAt (g ∘ f) x e := by
  rw [isLocalPowerAt_iff] at hf hg ⊢
  obtain ⟨φ₁, ψ₁, hxφ₁, hmaps₁, hφ₁x, hψ₁fx, hpow₁⟩ := hf
  obtain ⟨φ₂, ψ₂, hyφ₂, hmaps₂, hφ₂y, hψ₂gy, hpow₂⟩ := hg
  have hmodel : ∀ w ∈ φ₂.source, ψ₂ (g w) = φ₂ w := fun w hw ↦ by
    have h1 := hpow₂ (φ₂ w) (φ₂.map_source hw); rwa [φ₂.left_inv hw, pow_one] at h1
  have hφ₂_eq : φ₂ (f x) = 0 := by rw [← hmodel (f x) hyφ₂, hψ₂gy]
  let S_u : Set ℂ := {u : ℂ | u ^ e ∈ ψ₁.target ∩ ψ₁.symm ⁻¹' φ₂.source}
  have hopen_u : IsOpen S_u :=
    (ψ₁.symm.isOpen_inter_preimage φ₂.open_source).preimage (continuous_pow e)
  have he_ne : e ≠ 0 := by
    rintro rfl
    have h1 := hpow₁ (φ₁ x) (φ₁.map_source hxφ₁)
    rw [φ₁.left_inv hxφ₁, hψ₁fx, pow_zero] at h1
    exact zero_ne_one h1
  have h0_u : (0 : ℂ) ∈ S_u := by
    change (0 : ℂ) ^ e ∈ ψ₁.target ∩ ψ₁.symm ⁻¹' φ₂.source
    rw [zero_pow he_ne]
    have hψ₁0 : (0 : ℂ) ∈ ψ₁.target := by rw [← hψ₁fx]; exact ψ₁.map_source (hmaps₁ hxφ₁)
    refine ⟨hψ₁0, ?_⟩
    change ψ₁.symm 0 ∈ φ₂.source
    rw [← hψ₁fx, ψ₁.left_inv (hmaps₁ hxφ₁)]
    exact hyφ₂
  let φ' : OpenPartialHomeomorph X ℂ :=
    { toFun := φ₁, invFun := φ₁.symm,
      source := φ₁.source ∩ φ₁ ⁻¹' S_u,
      target := φ₁.target ∩ S_u,
      map_source' := fun z hz ↦ ⟨φ₁.map_source hz.1, hz.2⟩,
      map_target' := fun u hu ↦ ⟨φ₁.map_target hu.1, by
        change φ₁ (φ₁.symm u) ∈ S_u; rw [φ₁.right_inv hu.1]; exact hu.2⟩,
      left_inv' := fun z hz ↦ φ₁.left_inv hz.1,
      right_inv' := fun u hu ↦ φ₁.right_inv hu.1,
      open_source := φ₁.isOpen_inter_preimage hopen_u,
      open_target := φ₁.open_target.inter hopen_u,
      continuousOn_toFun := φ₁.continuousOn.mono inter_subset_left,
      continuousOn_invFun := φ₁.continuousOn_symm.mono inter_subset_left }
  let ψ' : OpenPartialHomeomorph Z ℂ := ψ₂.trans (φ₂.symm.trans ψ₁)
  refine ⟨φ', ψ', ⟨hxφ₁, by simpa [φ', hφ₁x] using h0_u⟩, fun z hz ↦ ?_, ?_, ?_, ?_⟩
  · have hz_u : (φ₁ z) ^ e ∈ ψ₁.target ∩ ψ₁.symm ⁻¹' φ₂.source := hz.2
    have hfz : f z = ψ₁.symm ((φ₁ z) ^ e) := by
      have h1 := hpow₁ (φ₁ z) (φ₁.map_source hz.1); rw [φ₁.left_inv hz.1] at h1
      exact (ψ₁.left_inv (hmaps₁ hz.1)).symm.trans (congrArg ψ₁.symm h1)
    have hfz_φ₂ : f z ∈ φ₂.source := by rw [hfz]; exact hz_u.2
    refine ⟨hmaps₂ hfz_φ₂, ?_, ?_⟩
    · change ψ₂ (g (f z)) ∈ φ₂.target
      rw [hmodel (f z) hfz_φ₂]; exact φ₂.map_source hfz_φ₂
    · change φ₂.symm (ψ₂ (g (f z))) ∈ ψ₁.source
      rw [hmodel (f z) hfz_φ₂, φ₂.left_inv hfz_φ₂]; exact hmaps₁ hz.1
  · simp [φ', hφ₁x]
  · have hφ₂0 : φ₂.symm 0 = f x := by rw [← hφ₂_eq, φ₂.left_inv hyφ₂]
    dsimp [ψ']
    rw [hψ₂gy, hφ₂0, hψ₁fx]
  · intro u hu
    obtain ⟨hu1, hu2⟩ := hu
    have hφ₁u : φ₁.symm u ∈ φ₁.source := φ₁.map_target hu1
    have h1 := hpow₁ u hu1
    have hf_u : f (φ₁.symm u) = ψ₁.symm (u ^ e) := by
      rw [← h1]; exact (ψ₁.left_inv (hmaps₁ hφ₁u)).symm
    have hfu_φ₂ : f (φ₁.symm u) ∈ φ₂.source := by rw [hf_u]; exact hu2.2
    change ψ₁ (φ₂.symm (ψ₂ (g (f (φ₁.symm u))))) = u ^ e
    rw [hmodel _ hfu_φ₂, φ₂.left_inv hfu_φ₂, hf_u, ψ₁.right_inv hu2.1]

lemma isLocalPowerAt_id_one {X : Type*} [TopologicalSpace X] (φ : OpenPartialHomeomorph X ℂ)
    {x : X} (hx : x ∈ φ.source) : IsLocalPowerAt id x 1 := by
  let φ' : OpenPartialHomeomorph X ℂ :=
    φ.trans (Homeomorph.subRight (φ x)).toOpenPartialHomeomorph
  refine isLocalPowerAt_iff.mpr ⟨φ', φ', ⟨hx, trivial⟩, fun _ h ↦ h, ?_, ?_, ?_⟩
  · change φ x - φ x = 0; exact sub_self _
  · change φ x - φ x = 0; exact sub_self _
  · intro u hu
    change φ' (φ'.symm u) = u ^ 1
    rw [φ'.right_inv hu, pow_one]

lemma isLocalPowerAt_onePointQrQuadIterate_coe {K : ℝ} (_hK : 1 < K) (θ : ℝ) (c : ℂ) (m : ℕ)
    {w : ℂ} {e : ℕ} (hpow : IsLocalPowerAt ((qrQuad K θ c)^[m]) w e) :
    IsLocalPowerAt (onePointQrQuadIterate K θ c m) (OnePoint.some w) e := by
  rw [isLocalPowerAt_iff] at hpow ⊢
  obtain ⟨φ, ψ, hwφ, hφ_maps, hφw, hψgw, hpow⟩ := hpow
  let ι : OpenPartialHomeomorph ℂ (OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph
  have hι_apply : ∀ u : ℂ, ι u = OnePoint.some u := fun u ↦
    congrFun OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_apply u
  have hι_symm_coe : ∀ u : ℂ, ι.symm (OnePoint.some u) = u := fun u ↦
    (congrArg ι.symm (hι_apply u).symm).trans (ι.left_inv trivial)
  refine ⟨ι.symm.trans φ, ι.symm.trans ψ,
    ⟨ι.map_source trivial, by
      change ι.symm (OnePoint.some w) ∈ φ.source
      rw [hι_symm_coe]; exact hwφ⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx_ι, hx_φ⟩
    have hx_eq : OnePoint.some (ι.symm x) = x :=
      (hι_apply _).symm.trans (ι.right_inv hx_ι)
    rw [← hx_eq, onePointQrQuadIterate_coe]
    refine ⟨ι.map_source trivial, ?_⟩
    change ι.symm (OnePoint.some (((qrQuad K θ c)^[m]) (ι.symm x))) ∈ ψ.source
    rw [hι_symm_coe]; exact hφ_maps hx_φ
  · change φ (ι.symm (OnePoint.some w)) = 0
    rw [hι_symm_coe]; exact hφw
  · rw [onePointQrQuadIterate_coe]
    change ψ (ι.symm (OnePoint.some (((qrQuad K θ c)^[m]) w))) = 0
    rw [hι_symm_coe]; exact hψgw
  · intro u hu
    have hu_mem : u ∈ φ.target ∩ φ.symm ⁻¹' ι.symm.target := hu
    have hsymm : (ι.symm.trans φ).symm u = OnePoint.some (φ.symm u) := hι_apply _
    rw [hsymm, onePointQrQuadIterate_coe]
    change ψ (ι.symm (OnePoint.some (((qrQuad K θ c)^[m]) (φ.symm u)))) = u ^ e
    rw [hι_symm_coe]; exact hpow u hu_mem.1

/-- Sum of local degrees over each fiber of `(qrQuad K θ c)^[m]` equals `2 ^ m` when `0` is
non-periodic (or away from critical values). -/
lemma sum_localDegreeAt_iterate_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (m : ℕ)
    (y : ℂ) (hnonper : (∀ j < m, (qrQuad K θ c)^[j + 1] 0 ≠ y) ∨
      (∀ k ≥ 1, (qrQuad K θ c)^[k] 0 ≠ 0)) :
    ∑ z ∈ (preimage_iterate_qrQuad_finite hK θ c m y).toFinset,
      Topology.localDegreeAt ((qrQuad K θ c)^[m]) z = 2 ^ m := by
  induction m generalizing y with
  | zero =>
    have hset : (preimage_iterate_qrQuad_finite hK θ c 0 y).toFinset = {y} := by
      ext z; simp
    rw [hset, Finset.sum_singleton, pow_zero]
    refine Topology.localDegreeAt_eq_of_isLocalPowerAt ?_
    exact isLocalPowerAt_iff.mpr
      ⟨(Homeomorph.subRight y).toOpenPartialHomeomorph,
        (Homeomorph.subRight y).toOpenPartialHomeomorph,
        trivial, fun _ _ ↦ trivial, by simp, by simp, fun u _ ↦ by simp⟩
  | succ m ih =>
    have hdeg_step : ∀ z ∈ ((qrQuad K θ c)^[m + 1]) ⁻¹' {y},
        Topology.localDegreeAt ((qrQuad K θ c)^[m + 1]) z =
          Topology.localDegreeAt (qrQuad K θ c) ((qrQuad K θ c)^[m] z) *
            Topology.localDegreeAt ((qrQuad K θ c)^[m]) z := by
      intro z hz
      rw [mem_preimage, mem_singleton_iff, Function.iterate_succ_apply'] at hz
      have hq_raw := isLocalPowerAt_qrQuad_all hK θ c ((qrQuad K θ c)^[m] z)
      by_cases hzm0 : (qrQuad K θ c)^[m] z = 0
      · rcases hnonper with hno_cv | hnp
        · exfalso
          have h0 := hno_cv 0 (Nat.zero_lt_succ m)
          rw [Function.iterate_succ_apply', Function.iterate_zero_apply, ← hzm0] at h0
          exact h0 hz
        · have hzm_pow : IsLocalPowerAt ((qrQuad K θ c)^[m]) z 1 :=
            (isLocalPowerAt_iterate_qrQuad hK θ c m z).1 fun j hj heq ↦ by
              have hper := hnp (m - j) (by omega)
              rw [← heq, ← Function.iterate_add_apply, show m - j + j = m by omega] at hper
              exact hper (hzm0.trans heq.symm)
          have hcomp_pow : IsLocalPowerAt ((qrQuad K θ c)^[m + 1]) z 2 :=
            (isLocalPowerAt_iterate_qrQuad hK θ c (m + 1) z).2 hnp ⟨m, Nat.lt_succ_self m, hzm0⟩
          rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hcomp_pow,
            Topology.localDegreeAt_eq_of_isLocalPowerAt (by simpa [hzm0] using hq_raw),
            Topology.localDegreeAt_eq_of_isLocalPowerAt hzm_pow]
      · have hq1 : IsLocalPowerAt (qrQuad K θ c) ((qrQuad K θ c)^[m] z) 1 := by
          simpa [hzm0] using hq_raw
        rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hq1, one_mul]
        have h_ih_hyp : (∀ j < m, (qrQuad K θ c)^[j + 1] 0 ≠ (qrQuad K θ c)^[m] z) ∨
            (∀ k ≥ 1, (qrQuad K θ c)^[k] 0 ≠ 0) :=
          hnonper.imp_left fun hno j hj heq ↦ by
            apply hno (j + 1) (Nat.succ_lt_succ hj)
            rw [Function.iterate_succ_apply' (qrQuad K θ c) (j + 1), heq, hz]
        have hex_pow : ∃ e : ℕ, IsLocalPowerAt ((qrQuad K θ c)^[m]) z e := by
          by_cases hex0 : ∃ j < m, (qrQuad K θ c)^[j] z = 0
          · rcases h_ih_hyp with hno | hnp
            · exfalso
              obtain ⟨j, hj, hj0⟩ := hex0
              apply hno (m - 1 - j) (by omega)
              rw [show m - 1 - j + 1 = m - j by omega, ← hj0, ← Function.iterate_add_apply,
                show m - j + j = m by omega]
            · exact ⟨2, (isLocalPowerAt_iterate_qrQuad hK θ c m z).2 hnp hex0⟩
          · push Not at hex0
            exact ⟨1, (isLocalPowerAt_iterate_qrQuad hK θ c m z).1 hex0⟩
        obtain ⟨e, he⟩ := hex_pow
        have hstep_eq : (qrQuad K θ c)^[m + 1] = qrQuad K θ c ∘ (qrQuad K θ c)^[m] :=
          Function.iterate_succ' (qrQuad K θ c) m
        have hcomp_e : IsLocalPowerAt ((qrQuad K θ c)^[m + 1]) z e := by
          rw [hstep_eq]
          exact isLocalPowerAt_one_comp_local he hq1
        rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hcomp_e,
          Topology.localDegreeAt_eq_of_isLocalPowerAt he]
    have h_ih_w : ∀ w ∈ qrQuad K θ c ⁻¹' {y},
        (∀ j < m, (qrQuad K θ c)^[j + 1] 0 ≠ w) ∨ (∀ k ≥ 1, (qrQuad K θ c)^[k] 0 ≠ 0) := by
      intro w hw
      rw [mem_preimage, mem_singleton_iff] at hw
      exact hnonper.imp_left fun hno j hj heq ↦ by
        apply hno (j + 1) (Nat.succ_lt_succ hj)
        rw [Function.iterate_succ_apply' (qrQuad K θ c) (j + 1), heq, hw]
    let u : ℂ := if y - c = 0 then 0 else Complex.exp (Complex.log (y - c) / 2)
    have hu : y - c = u * u := by
      dsimp [u]
      split_ifs with h0
      · simp [h0]
      · rw [← Complex.exp_add, add_halves, Complex.exp_log h0]
    let e_st := stretchHomeomorph (zero_lt_one.trans hK) θ
    let p₁ : ℂ := e_st.symm u
    let p₂ : ℂ := e_st.symm (-u)
    have hp₁_eval : qrQuad K θ c p₁ = y := by
      rw [qrQuad_apply, quadPoly_apply]
      change (e_st p₁) ^ 2 + c = y
      rw [e_st.apply_symm_apply]; linear_combination -hu + sq u
    have hp₂_eval : qrQuad K θ c p₂ = y := by
      rw [qrQuad_apply, quadPoly_apply]
      change (e_st p₂) ^ 2 + c = y
      rw [e_st.apply_symm_apply, neg_sq]; linear_combination -hu + sq u
    have hpre1 : qrQuad K θ c ⁻¹' {y} = {p₁, p₂} := by
      ext w; simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
      constructor
      · intro hw
        have hsq : (e_st w) ^ 2 = u ^ 2 := by
          change (stretchMap K θ w) ^ 2 = u ^ 2
          rw [qrQuad_apply, quadPoly_apply] at hw
          linear_combination hw + hu + sq u
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
        · left; exact e_st.injective (by rwa [e_st.apply_symm_apply])
        · right; exact e_st.injective (by rwa [e_st.apply_symm_apply])
      · rintro (rfl | rfl)
        · exact hp₁_eval
        · exact hp₂_eval
    by_cases hyc : y = c
    · subst hyc
      have hu0 : u = 0 := mul_self_eq_zero.mp (by linear_combination -hu)
      have hp0 : p₁ = 0 := by
        dsimp [p₁]; rw [hu0]; exact e_st.symm.injective (by simp [e_st, stretchMap_apply])
      have hp2_0 : p₂ = 0 := by
        dsimp [p₂]; rw [hu0, neg_zero]; exact e_st.symm.injective (by simp [e_st, stretchMap_apply])
      have hpre1_0 : qrQuad K θ y ⁻¹' {y} = {0} := by rw [hpre1, hp0, hp2_0]; simp
      have hfin_eq : (preimage_iterate_qrQuad_finite hK θ y (m + 1) y).toFinset =
          (preimage_iterate_qrQuad_finite hK θ y m 0).toFinset := by
        ext z
        simp only [Finite.mem_toFinset, mem_preimage, mem_singleton_iff,
          Function.iterate_succ_apply']
        rw [← mem_singleton_iff, ← mem_preimage, hpre1_0, mem_singleton_iff]
      rw [hfin_eq]
      have hsum_congr : ∑ z ∈ (preimage_iterate_qrQuad_finite hK θ y m 0).toFinset,
          Topology.localDegreeAt ((qrQuad K θ y)^[m + 1]) z =
          ∑ z ∈ (preimage_iterate_qrQuad_finite hK θ y m 0).toFinset,
            2 * Topology.localDegreeAt ((qrQuad K θ y)^[m]) z := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hz0 : (qrQuad K θ y)^[m] z = 0 := by
          simpa using (preimage_iterate_qrQuad_finite hK θ y m 0).mem_toFinset.mp hz
        have hz_mem : z ∈ ((qrQuad K θ y)^[m + 1]) ⁻¹' {y} := by
          rw [mem_preimage, mem_singleton_iff, Function.iterate_succ_apply', hz0]
          simp [qrQuad_apply, quadPoly_apply, stretchMap_apply]
        rw [hdeg_step z hz_mem, hz0]
        have hq0 : Topology.localDegreeAt (qrQuad K θ y) 0 = 2 :=
          Topology.localDegreeAt_eq_of_isLocalPowerAt
            (by simpa using isLocalPowerAt_qrQuad_all hK θ y 0)
        rw [hq0]
      rw [hsum_congr, ← Finset.mul_sum, ih 0 (h_ih_w 0 (by simp [hpre1_0])), pow_succ']
    · have hu_ne : u ≠ 0 := fun h0 ↦ hyc (sub_eq_zero.mp (by rw [hu, h0, zero_mul]))
      have hp_ne : p₁ ≠ p₂ := fun h ↦ by
        have hinj : u = -u := e_st.symm.injective h
        have : (2 : ℂ) * u = 0 := by linear_combination hinj
        exact mul_ne_zero two_ne_zero hu_ne this
      let F₁ := (preimage_iterate_qrQuad_finite hK θ c m p₁).toFinset
      let F₂ := (preimage_iterate_qrQuad_finite hK θ c m p₂).toFinset
      have hfin_eq : (preimage_iterate_qrQuad_finite hK θ c (m + 1) y).toFinset = F₁ ∪ F₂ := by
        ext z
        simp only [F₁, F₂, Finite.mem_toFinset, Finset.mem_union, mem_preimage, mem_singleton_iff,
          Function.iterate_succ_apply']
        rw [← mem_singleton_iff, ← mem_preimage, hpre1]
        simp
      have hdisj : Disjoint F₁ F₂ := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have h1 : (qrQuad K θ c)^[m] z = p₁ := by simpa [F₁] using hz1
        have h2 : (qrQuad K θ c)^[m] z = p₂ := by simpa [F₂] using hz2
        exact hp_ne (h1.symm.trans h2)
      rw [hfin_eq, Finset.sum_union hdisj]
      have hsum1 : ∑ z ∈ F₁, Topology.localDegreeAt ((qrQuad K θ c)^[m + 1]) z =
          ∑ z ∈ F₁, Topology.localDegreeAt ((qrQuad K θ c)^[m]) z := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzp1 : (qrQuad K θ c)^[m] z = p₁ := by simpa [F₁] using hz
        have hzp1_ne : p₁ ≠ 0 := fun h0 ↦ hyc <| hp₁_eval.symm.trans (by
          rw [h0]; simp [qrQuad_apply, quadPoly_apply, stretchMap_apply])
        have hz_mem : z ∈ ((qrQuad K θ c)^[m + 1]) ⁻¹' {y} := by
          rw [mem_preimage, mem_singleton_iff, Function.iterate_succ_apply', hzp1]
          exact hp₁_eval
        rw [hdeg_step z hz_mem, hzp1]
        have hq1 : Topology.localDegreeAt (qrQuad K θ c) p₁ = 1 :=
          Topology.localDegreeAt_eq_of_isLocalPowerAt
            (by simpa [hzp1_ne] using isLocalPowerAt_qrQuad_all hK θ c p₁)
        rw [hq1, one_mul]
      have hsum2 : ∑ z ∈ F₂, Topology.localDegreeAt ((qrQuad K θ c)^[m + 1]) z =
          ∑ z ∈ F₂, Topology.localDegreeAt ((qrQuad K θ c)^[m]) z := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzp2 : (qrQuad K θ c)^[m] z = p₂ := by simpa [F₂] using hz
        have hzp2_ne : p₂ ≠ 0 := fun h0 ↦ hyc <| hp₂_eval.symm.trans (by
          rw [h0]; simp [qrQuad_apply, quadPoly_apply, stretchMap_apply])
        have hz_mem : z ∈ ((qrQuad K θ c)^[m + 1]) ⁻¹' {y} := by
          rw [mem_preimage, mem_singleton_iff, Function.iterate_succ_apply', hzp2]
          exact hp₂_eval
        rw [hdeg_step z hz_mem, hzp2]
        have hq2 : Topology.localDegreeAt (qrQuad K θ c) p₂ = 1 :=
          Topology.localDegreeAt_eq_of_isLocalPowerAt
            (by simpa [hzp2_ne] using isLocalPowerAt_qrQuad_all hK θ c p₂)
        rw [hq2, one_mul]
      rw [hsum1, hsum2, ih p₁ (h_ih_w p₁ (by simp [hpre1])),
        ih p₂ (h_ih_w p₂ (by simp [hpre1])), pow_succ']
      ring

/-- Unified Riemann–Hurwitz decomposition when $E_{K,\theta,c}(2^m t)$ is a Jordan curve disjoint
from the critical values $\{(H_{K,\theta,c})^{j+1}(0) : j < m\}$. -/
theorem equipotential_preimage_riemannHurwitz {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ)
    {t : ℝ} (ht : 0 < t) (m : ℕ)
    (hC : IsJordanCurve (equipotentialSet K θ c ((2 : ℝ) ^ m * t)))
    (hcrit : ∀ j < m, (qrQuad K θ c)^[j + 1] 0 ∉ equipotentialSet K θ c ((2 : ℝ) ^ m * t))
    (hnonper : (∀ w ∈ superlevelSet K θ c t, ∀ j < m, (qrQuad K θ c)^[j] w ≠ 0) ∨
      (∀ k ≥ 1, (qrQuad K θ c)^[k] 0 ≠ 0)) :
    ∃ (_ : Finite (ConnectedComponents ↥(equipotentialSet K θ c t))),
      (∀ cc : ConnectedComponents ↥(equipotentialSet K θ c t),
        IsJordanCurve (Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc}))) ∧
      Topology.IsFiniteJordanDomain (sphericalSuperlevelSet K θ c t)
        (@Nat.card (ConnectedComponents ↥(equipotentialSet K θ c t))) ∧
      ∃ (hbranch : {z : ↥(sphericalSuperlevelSet K θ c t) |
          1 < Topology.localDegreeAt (fun z : ↥(sphericalSuperlevelSet K θ c t) ↦
            (⟨onePointQrQuadIterate K θ c m z.1, by
              rcases z with ⟨zval, hzval⟩
              induction zval using OnePoint.rec with
              | infty => simp
              | coe w =>
                simp only [onePointQrQuadIterate_coe, mem_sphericalSuperlevelSet_coe_iff,
                  mem_superlevelSet_iff] at hzval ⊢
                rw [qrGreen_iterate_qrQuad' hK θ c]
                exact mul_lt_mul_of_pos_left hzval (by positivity)⟩ :
              ↥(sphericalSuperlevelSet K θ c ((2 : ℝ) ^ m * t)))) z}.Finite),
        (2 : ℤ) - (@Nat.card (ConnectedComponents ↥(equipotentialSet K θ c t)) : ℤ) =
          ((2 ^ m : ℕ) : ℤ) -
            ((∑ z ∈ hbranch.toFinset,
              (Topology.localDegreeAt (fun z : ↥(sphericalSuperlevelSet K θ c t) ↦
                (⟨onePointQrQuadIterate K θ c m z.1, by
                  rcases z with ⟨zval, hzval⟩
                  induction zval using OnePoint.rec with
                  | infty => simp
                  | coe w =>
                    simp only [onePointQrQuadIterate_coe, mem_sphericalSuperlevelSet_coe_iff,
                      mem_superlevelSet_iff] at hzval ⊢
                    rw [qrGreen_iterate_qrQuad' hK θ c]
                    exact mul_lt_mul_of_pos_left hzval (by positivity)⟩ :
                  ↥(sphericalSuperlevelSet K θ c ((2 : ℝ) ^ m * t)))) z - 1) : ℕ) : ℤ) := by
  classical
  let E_t : Set ℂ := equipotentialSet K θ c t
  let C : Set ℂ := equipotentialSet K θ c ((2 : ℝ) ^ m * t)
  have h2mt_pos : 0 < (2 : ℝ) ^ m * t := mul_pos (by positivity) ht
  have hEt_pre : E_t = ((qrQuad K θ c)^[m]) ⁻¹' C :=
    (preimage_iterate_equipotentialSet hK θ c m t).symm
  let compSet : ConnectedComponents ↥E_t → Set ℂ := fun cc ↦
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc})
  have hcomp_eq : ∀ (cc : ConnectedComponents ↥E_t) (x₀ : ↥E_t),
      ConnectedComponents.mk x₀ = cc →
      compSet cc = connectedComponentIn (((qrQuad K θ c)^[m]) ⁻¹' C) x₀.1 := by
    intro cc x₀ hx₀
    rw [← hEt_pre]
    ext z; simp only [compSet, mem_image, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hcc : ConnectedComponents.mk x = ConnectedComponents.mk x₀ := hx.trans hx₀.symm
      rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq x.2 x₀.2] at hcc
      exact hcc ▸ mem_connectedComponentIn x.2
    · intro hz
      have hzE : z ∈ E_t := connectedComponentIn_subset E_t x₀.1 hz
      refine ⟨⟨z, hzE⟩, ?_, rfl⟩
      rw [← hx₀, ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hzE x₀.2]
      exact (connectedComponentIn_eq hz).symm
  have hcomp_jc : ∀ cc : ConnectedComponents ↥E_t,
      IsJordanCurve (compSet cc) ∧
        ((qrQuad K θ c)^[m]) '' compSet cc = C ∧
        ((qrQuad K θ c)^[m]) '' jordanInside (compSet cc) = jordanInside C := by
    intro cc
    obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe cc
    rw [hcomp_eq cc x₀ hx₀]
    exact isJordanCurve_component_preimage_jordanCurve hK θ c m hC hcrit (hEt_pre ▸ x₀.2)
  have hcomp_sub_Et : ∀ cc : ConnectedComponents ↥E_t, compSet cc ⊆ E_t := by
    rintro cc _ ⟨x, _, rfl⟩; exact x.2
  have hin_lt_t : ∀ (cc : ConnectedComponents ↥E_t) (w : ℂ),
      w ∈ jordanInside (compSet cc) → qrGreen K θ c w < t := by
    intro cc w hw
    have hfw_in : (qrQuad K θ c)^[m] w ∈ jordanInside C := (hcomp_jc cc).2.2 ▸ ⟨w, hw, rfl⟩
    have hnot_out : (qrQuad K θ c)^[m] w ∉ jordanOutside C := by
      have hdisj : Disjoint (jordanInside C) (jordanOutside C) :=
        disjoint_left.mpr fun u hu1 hu2 ↦ by
        rw [TauCeti.jordanOutside_def] at hu2
        exact hu2 (TauCeti.jordanInside_subset_filledHull C hu1)
      exact disjoint_left.mp hdisj hfw_in
    rw [← superlevelSet_eq_jordanOutside_of_isJordanCurve hK θ c h2mt_pos hC] at hnot_out
    have hle : qrGreen K θ c ((qrQuad K θ c)^[m] w) ≤ (2 : ℝ) ^ m * t := not_lt.mp hnot_out
    have hne : qrGreen K θ c ((qrQuad K θ c)^[m] w) ≠ (2 : ℝ) ^ m * t := by
      intro heq
      have hwC : (qrQuad K θ c)^[m] w ∈ C := heq
      have hw_compl : (qrQuad K θ c)^[m] w ∈ jordanInside C ∪ jordanOutside C := Or.inl hfw_in
      rw [TauCeti.jordanInside_union_jordanOutside] at hw_compl
      exact hw_compl hwC
    have hlt : qrGreen K θ c ((qrQuad K θ c)^[m] w) < (2 : ℝ) ^ m * t := lt_of_le_of_ne hle hne
    rw [qrGreen_iterate_qrQuad' hK θ c] at hlt
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have hcomp_disj : Pairwise fun cc₁ cc₂ ↦ Disjoint (compSet cc₁) (compSet cc₂) := by
    intro cc₁ cc₂ hne
    rw [disjoint_left]
    rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hxeq⟩
    have h1 : ConnectedComponents.mk x₁ = cc₁ := hx₁
    have h2 : ConnectedComponents.mk x₂ = cc₂ := hx₂
    exact hne (h1.symm.trans ((congrArg ConnectedComponents.mk (Subtype.ext hxeq.symm)).trans h2))
  have hsub_gen : ∀ (W₁ W₂ : Set ℂ), IsOpen W₁ → IsConnected W₂ → Disjoint W₂ (frontier W₁) →
      (W₂ ∩ W₁).Nonempty → W₂ ⊆ W₁ := by
    intro W₁ W₂ hW₁ hW₂ hdisj_fr hne
    have hdecomp : W₂ ⊆ W₁ ∪ interior W₁ᶜ := fun x hx ↦ by
      by_cases hx1 : x ∈ W₁
      · exact Or.inl hx1
      · refine Or.inr ?_
        have hnot_fr : x ∉ frontier W₁ := disjoint_left.mp hdisj_fr hx
        rw [frontier_eq_closure_inter_closure, mem_inter_iff, not_and] at hnot_fr
        rw [← compl_compl W₁, interior_compl, mem_compl_iff]
        intro hcl; rw [compl_compl] at hcl; exact hnot_fr hcl (subset_closure hx1)
    by_contra hnot_sub; obtain ⟨w, hw2, hwn1⟩ := not_subset.mp hnot_sub
    obtain ⟨y, _, hy1, hy_int⟩ := hW₂.isPreconnected W₁ (interior W₁ᶜ) hW₁ isOpen_interior
      hdecomp hne ⟨w, hw2, (hdecomp hw2).resolve_left hwn1⟩
    exact interior_subset hy_int hy1
  have hhull_disj :
      Pairwise fun cc₁ cc₂ ↦ Disjoint (filledHull (compSet cc₁)) (filledHull (compSet cc₂)) := by
    intro cc₁ cc₂ hne
    have h1_jc := (hcomp_jc cc₁).1
    have h2_jc := (hcomp_jc cc₂).1
    have hc2_out1 : compSet cc₂ ⊆ jordanOutside (compSet cc₁) := by
      intro z hz2
      have hzc : z ∈ jordanInside (compSet cc₁) ∪ jordanOutside (compSet cc₁) := by
        rw [TauCeti.jordanInside_union_jordanOutside]
        exact disjoint_left.mp (hcomp_disj hne.symm) hz2
      refine hzc.resolve_left fun hzin ↦ ?_
      have hlt := hin_lt_t cc₁ z hzin
      have heq : qrGreen K θ c z = t := hcomp_sub_Et cc₂ hz2
      linarith
    have hc1_out2 : compSet cc₁ ⊆ jordanOutside (compSet cc₂) := by
      intro z hz1
      have hzc : z ∈ jordanInside (compSet cc₂) ∪ jordanOutside (compSet cc₂) := by
        rw [TauCeti.jordanInside_union_jordanOutside]
        exact disjoint_left.mp (hcomp_disj hne) hz1
      refine hzc.resolve_left fun hzin ↦ ?_
      have hlt := hin_lt_t cc₂ z hzin
      have heq : qrGreen K θ c z = t := hcomp_sub_Et cc₁ hz1
      linarith
    have hin2_out1 : jordanInside (compSet cc₂) ⊆ jordanOutside (compSet cc₁) := by
      have hdisj_fr :
          Disjoint (jordanInside (compSet cc₂)) (frontier (jordanOutside (compSet cc₁))) := by
        rw [h1_jc.frontier_jordanOutside]
        exact disjoint_left.mpr fun z hzin hzc1 ↦ by
          have hz_out2 : z ∈ jordanOutside (compSet cc₂) := hc1_out2 hzc1
          rw [TauCeti.jordanOutside_def] at hz_out2
          exact hz_out2 (TauCeti.jordanInside_subset_filledHull _ hzin)
      obtain ⟨x₂, hx₂⟩ := ConnectedComponents.surjective_coe cc₂
      have hx₂_mem : x₂.1 ∈ compSet cc₂ := ⟨x₂, hx₂, rfl⟩
      have hx₂_cl : x₂.1 ∈ closure (jordanInside (compSet cc₂)) := by
        rw [h2_jc.closure_jordanInside]
        exact (TauCeti.jordanInside_union_self (compSet cc₂)).subset (Or.inr hx₂_mem)
      obtain ⟨w_m, hw_out1, hw_in2⟩ := _root_.mem_closure_iff.mp hx₂_cl
        (jordanOutside (compSet cc₁)) h1_jc.isOpen_jordanOutside (hc2_out1 hx₂_mem)
      exact hsub_gen (jordanOutside (compSet cc₁)) (jordanInside (compSet cc₂))
        h1_jc.isOpen_jordanOutside h2_jc.isConnected_jordanInside hdisj_fr
        ⟨w_m, hw_in2, hw_out1⟩
    rw [disjoint_left]
    intro z hz1 hz2
    rw [← TauCeti.jordanInside_union_self (compSet cc₂)] at hz2
    have hz_out1 : z ∈ jordanOutside (compSet cc₁) :=
      hz2.elim (fun h ↦ hin2_out1 h) (fun h ↦ hc2_out1 h)
    rw [TauCeti.jordanOutside_def] at hz_out1
    exact hz_out1 hz1
  obtain ⟨y₀, hy₀⟩ := hC.isConnected_jordanInside.nonempty
  choose w_cc hw_in hw_eq using fun cc : ConnectedComponents ↥E_t ↦
    ((hcomp_jc cc).2.2.symm ▸ hy₀ : y₀ ∈ ((qrQuad K θ c)^[m]) '' jordanInside (compSet cc))
  have hw_inj : Function.Injective w_cc := by
    intro cc₁ cc₂ heq
    by_contra hne
    have hdisj : Disjoint (jordanInside (compSet cc₁)) (jordanInside (compSet cc₂)) :=
      (hhull_disj hne).mono (TauCeti.jordanInside_subset_filledHull _)
        (TauCeti.jordanInside_subset_filledHull _)
    exact disjoint_left.mp hdisj (hw_in cc₁) (heq ▸ hw_in cc₂)
  have hfin_set : Set.Finite (Set.range w_cc) :=
    (preimage_iterate_qrQuad_finite hK θ c m y₀).subset (by rintro _ ⟨cc, rfl⟩; exact hw_eq cc)
  have hfin_cc : Finite (ConnectedComponents ↥E_t) := by
    have : Finite (Set.range w_cc) := hfin_set.to_subtype
    exact Finite.of_injective (Set.rangeFactorization w_cc) (hw_inj.codRestrict _)
  let d₁ : ℕ := Nat.card (ConnectedComponents ↥E_t)
  let e_cc : Fin d₁ ≃ ConnectedComponents ↥E_t := (Finite.equivFin (ConnectedComponents ↥E_t)).symm
  have hd₁_pos : 1 ≤ d₁ := by
    obtain ⟨u₀, hu₀⟩ := hC.isConnected.nonempty
    obtain ⟨z₀, hz₀⟩ := (surjective_onePointQrQuadIterate hK θ c m) (OnePoint.some u₀)
    induction z₀ using OnePoint.rec with
    | infty => simp at hz₀
    | coe w₀ =>
      have hw₀E : w₀ ∈ E_t := by
        rw [hEt_pre, mem_preimage]
        have hz_eq : (qrQuad K θ c)^[m] w₀ = u₀ :=
          OnePoint.coe_injective (by simpa [onePointQrQuadIterate_coe] using hz₀)
        rw [hz_eq]
        exact hu₀
      have _ : Nonempty (ConnectedComponents ↥E_t) := ⟨ConnectedComponents.mk ⟨w₀, hw₀E⟩⟩
      exact Nat.card_pos
  have hEt_union : E_t = ⋃ i : Fin d₁, compSet (e_cc i) := by
    ext z; simp only [mem_iUnion]
    refine ⟨fun hz ↦ ⟨e_cc.symm (ConnectedComponents.mk ⟨z, hz⟩),
      ⟨(⟨z, hz⟩ : ↥E_t), by simp, rfl⟩⟩, fun ⟨i, hi⟩ ↦ hcomp_sub_Et (e_cc i) hi⟩
  let D_dom : Set (OnePoint ℂ) := (OnePoint.some '' ⋃ i : Fin d₁, filledHull (compSet (e_cc i)))ᶜ
  have hD_dom_fjd : Topology.IsFiniteJordanDomain D_dom d₁ := by
    refine Topology.isFiniteJordanDomain_iff.mpr (Or.inr ⟨Homeomorph.refl (OnePoint ℂ),
      fun i ↦ compSet (e_cc i), ⟨∞, by simp [D_dom], rfl⟩,
      fun i ↦ (hcomp_jc (e_cc i)).1,
      fun i j hij ↦ hcomp_disj (e_cc.injective.ne hij),
      fun i j hij ↦ hhull_disj (e_cc.injective.ne hij), ?_⟩)
    simp [D_dom]
  have hD_dom_eq : D_dom = sphericalSuperlevelSet K θ c t := by
    have hU_eq : superlevelSet K θ c t = (⋃ i : Fin d₁, filledHull (compSet (e_cc i)))ᶜ := by
      let U_hull : Set ℂ := (⋃ i : Fin d₁, filledHull (compSet (e_cc i)))ᶜ
      let U : Set ℂ := superlevelSet K θ c t
      have hUhull_open : IsOpen U_hull := by
        rw [← isClosed_compl_iff, compl_compl]
        exact isClosed_iUnion_of_finite fun i ↦ (hcomp_jc (e_cc i)).1.isCompact_filledHull.isClosed
      have hUhull_conn : IsConnected U_hull := by
        obtain ⟨R_h, hRh⟩ := (isCompact_iUnion fun i : Fin d₁ ↦
          (hcomp_jc (e_cc i)).1.isCompact_filledHull).isBounded.subset_closedBall 0
        let Ext_h : Set ℂ := {z : ℂ | max R_h 0 + 1 < ‖z‖}
        have hExth_sub : Ext_h ⊆ U_hull := by
          intro z hz hmem
          have hle := hRh hmem; rw [Metric.mem_closedBall, dist_zero_right] at hle
          have hz' : max R_h 0 + 1 < ‖z‖ := hz
          linarith [le_max_left R_h 0]
        have hExth_conn : IsConnected Ext_h := by
          have heq : Ext_h = jordanOutside (Metric.sphere (0 : ℂ) (max R_h 0 + 1)) := by
            rw [TauCeti.jordanOutside_sphere 0 (by positivity)]
            ext z; simp [Ext_h, Metric.mem_closedBall, dist_zero_right]
          rw [heq]; exact (TauCeti.isJordanCurve_sphere 0 (by positivity)).isConnected_jordanOutside
        refine ⟨hExth_conn.nonempty.mono hExth_sub, fun A B hA hB hsub hneA hneB ↦ ?_⟩
        by_contra hdisj
        rw [not_nonempty_iff_eq_empty] at hdisj
        have hdisj_AB : Disjoint (U_hull ∩ A) (U_hull ∩ B) := by
          rw [disjoint_left]; intro z hzA hzB
          have hmem : z ∈ (∅ : Set ℂ) :=
            hdisj ▸ (⟨hzA.1, hzA.2, hzB.2⟩ : z ∈ U_hull ∩ (A ∩ B))
          exact hmem
        have hstep_sep : ∀ (W₁ W₂ : Set ℂ), IsOpen W₁ → IsOpen W₂ → Disjoint W₁ W₂ →
            W₁ ∪ W₂ = U_hull → Ext_h ⊆ W₁ → W₂.Nonempty → False := by
          intro W₁ W₂ hW₁ hW₂ hW_disj hW_union hExtW₁ ⟨w₂, hw₂⟩
          let O₁ : Set (OnePoint ℂ) := OnePoint.some '' W₁ ∪ {∞}
          let O₂ : Set (OnePoint ℂ) := OnePoint.some '' W₂
          have hO₁_open : IsOpen O₁ := by
            have h1 : O₁ = (OnePoint.some '' W₁) ∪
                (OnePoint.some '' Metric.closedBall 0 (max R_h 0 + 1))ᶜ := by
              ext x; induction x using OnePoint.rec with
              | infty => simp [O₁]
              | coe z =>
                simp only [O₁, mem_union, coe_injective.mem_set_image, mem_singleton_iff,
                  OnePoint.coe_ne_infty, or_false, mem_compl_iff, Metric.mem_closedBall,
                  dist_zero_right, not_le]
                exact ⟨Or.inl, fun h ↦ h.elim id fun hgt ↦
                  (show z ∈ W₁ ∪ W₂ by rw [hW_union]; exact hExth_sub hgt).elim id
                    fun hw₂' ↦ False.elim (disjoint_left.mp hW_disj (hExtW₁ hgt) hw₂')⟩
            rw [h1]
            exact (OnePoint.isOpenEmbedding_coe.isOpenMap W₁ hW₁).union
              ((isCompact_closedBall (0 : ℂ) (max R_h 0 + 1)).image
                OnePoint.continuous_coe).isClosed.isOpen_compl
          have hO₂_open : IsOpen O₂ := OnePoint.isOpenEmbedding_coe.isOpenMap W₂ hW₂
          have hO_disj : Disjoint O₁ O₂ := by
            rw [disjoint_left]; rintro x (⟨z, hz1, rfl⟩ | rfl) ⟨w, hz2, hzw⟩
            · obtain rfl := coe_injective hzw
              exact disjoint_left.mp hW_disj hz1 hz2
            · exact OnePoint.coe_ne_infty w hzw
          have hD_sub : D_dom ⊆ O₁ ∪ O₂ := by
            intro x hx; induction x using OnePoint.rec with
            | infty => exact Or.inl (Or.inr rfl)
            | coe z =>
              have hzUh : z ∈ U_hull := by simpa [D_dom, U_hull] using hx
              rcases (hW_union ▸ hzUh : z ∈ W₁ ∪ W₂) with hz1 | hz2
              · exact Or.inl (Or.inl ⟨z, hz1, rfl⟩)
              · exact Or.inr ⟨z, hz2, rfl⟩
          have hsep := hD_dom_fjd.isConnected.isPreconnected O₁ O₂ hO₁_open hO₂_open hD_sub
            ⟨∞, by simp [D_dom], Or.inr rfl⟩
            ⟨OnePoint.some w₂, by
              have hw₂U : w₂ ∈ U_hull := hW_union ▸ Or.inr hw₂
              simpa [D_dom, U_hull] using hw₂U, ⟨w₂, hw₂, rfl⟩⟩
          obtain ⟨y, _, hy1, hy2⟩ := hsep
          exact disjoint_left.mp hO_disj hy1 hy2
        have hunion_AB : (U_hull ∩ A) ∪ (U_hull ∩ B) = U_hull := by
          ext z; simp only [mem_union, mem_inter_iff]
          exact ⟨fun h ↦ h.elim And.left And.left,
            fun hz ↦ (hsub hz).elim (fun h ↦ Or.inl ⟨hz, h⟩) fun h ↦ Or.inr ⟨hz, h⟩⟩
        rcases hExth_conn.isPreconnected.subset_or_subset (hUhull_open.inter hA)
          (hUhull_open.inter hB) hdisj_AB (hunion_AB.symm ▸ hExth_sub) with hExtA | hExtB
        · exact hstep_sep (U_hull ∩ A) (U_hull ∩ B) (hUhull_open.inter hA)
            (hUhull_open.inter hB) hdisj_AB hunion_AB hExtA hneB
        · exact hstep_sep (U_hull ∩ B) (U_hull ∩ A) (hUhull_open.inter hB)
            (hUhull_open.inter hA) hdisj_AB.symm (union_comm _ _ ▸ hunion_AB) hExtB hneA
      have hfr_Uhull : frontier U_hull = E_t := by
        have hcl_F : IsClosed (⋃ i : Fin d₁, filledHull (compSet (e_cc i))) :=
          isClosed_iUnion_of_finite fun i ↦ (hcomp_jc (e_cc i)).1.isCompact_filledHull.isClosed
        have hint_F : interior (⋃ i : Fin d₁, filledHull (compSet (e_cc i))) =
            ⋃ i : Fin d₁, jordanInside (compSet (e_cc i)) := by
          refine Subset.antisymm (fun z hz ↦ ?_) (interior_maximal
            (iUnion_mono fun i ↦ TauCeti.jordanInside_subset_filledHull _)
            (isOpen_iUnion fun i ↦ (hcomp_jc (e_cc i)).1.isOpen_jordanInside))
          have hzF : z ∈ ⋃ i : Fin d₁, filledHull (compSet (e_cc i)) := interior_subset hz
          rcases mem_iUnion.mp hzF with ⟨i, hzi⟩
          rw [← TauCeti.jordanInside_union_self (compSet (e_cc i))] at hzi
          rcases hzi with hzin | hzc
          · exact mem_iUnion.mpr ⟨i, hzin⟩
          · exfalso
            have hfr_i : z ∈ frontier (jordanOutside (compSet (e_cc i))) :=
              (hcomp_jc (e_cc i)).1.frontier_jordanOutside.symm ▸ hzc
            let U_nbhd : Set ℂ := interior (⋃ k : Fin d₁, filledHull (compSet (e_cc k))) ∩
              ⋂ j : {j : Fin d₁ // j ≠ i}, (filledHull (compSet (e_cc j.1)))ᶜ
            have hU_nbhd_open : IsOpen U_nbhd := isOpen_interior.inter
              (isOpen_iInter_of_finite fun j ↦
                (hcomp_jc (e_cc j.1)).1.isCompact_filledHull.isClosed.isOpen_compl)
            have hz_nbhd : z ∈ U_nbhd := ⟨hz, mem_iInter.mpr fun j hzj ↦
              disjoint_left.mp (hhull_disj (e_cc.injective.ne j.2)) hzj
                ((TauCeti.jordanInside_union_self (compSet (e_cc i))).subset (Or.inr hzc))⟩
            obtain ⟨w, ⟨hw_int, hw_not_other⟩, hw_out⟩ :=
              _root_.mem_closure_iff.mp hfr_i.1 U_nbhd hU_nbhd_open hz_nbhd
            have hwF : w ∈ ⋃ j : Fin d₁, filledHull (compSet (e_cc j)) := interior_subset hw_int
            rcases mem_iUnion.mp hwF with ⟨j, hwj⟩
            by_cases hij : j = i
            · subst hij; rw [TauCeti.jordanOutside_def] at hw_out; exact hw_out hwj
            · exact mem_iInter.mp hw_not_other ⟨j, hij⟩ hwj
        rw [frontier_compl, frontier, hcl_F.closure_eq, hint_F]
        ext z; simp only [Set.mem_sdiff, mem_iUnion]
        have hmem_Et : z ∈ E_t ↔ ∃ i, z ∈ compSet (e_cc i) := by
          conv_lhs => rw [hEt_union]
          exact mem_iUnion
        rw [hmem_Et]
        constructor
        · rintro ⟨⟨i, hzi⟩, hnot_in⟩
          refine ⟨i, ?_⟩
          rw [← TauCeti.jordanInside_union_self (compSet (e_cc i))] at hzi
          exact hzi.resolve_left fun hzin ↦ hnot_in ⟨i, hzin⟩
        · rintro ⟨i, hzc⟩
          refine ⟨⟨i, (TauCeti.jordanInside_union_self (compSet (e_cc i))).subset
            (Or.inr hzc)⟩, ?_⟩
          rintro ⟨j, hwj⟩
          by_cases hij : j = i
          · subst hij
            have hdisj := TauCeti.disjoint_jordanInside_self (compSet (e_cc j))
            exact disjoint_left.mp hdisj hwj hzc
          · exact disjoint_left.mp (hhull_disj (e_cc.injective.ne hij))
              (TauCeti.jordanInside_subset_filledHull _ hwj)
              ((TauCeti.jordanInside_union_self (compSet (e_cc i))).subset (Or.inr hzc))
      have hdisj_UhU : Disjoint U_hull E_t := by
        rw [disjoint_left]; intro z hzUh hzE
        have hcl : z ∈ (⋃ i : Fin d₁, filledHull (compSet (e_cc i))) := by
          rw [hEt_union] at hzE; rcases mem_iUnion.mp hzE with ⟨i, hzi⟩
          exact mem_iUnion.mpr ⟨i, (TauCeti.jordanInside_union_self _).subset (Or.inr hzi)⟩
        exact hzUh hcl
      have hdisj_UE : Disjoint U E_t := disjoint_left.mpr fun z hzU hzE ↦ by
        change t < qrGreen K θ c z at hzU; change qrGreen K θ c z = t at hzE; linarith
      obtain ⟨R_t, _, hRt_sub⟩ := exists_radius_subset_superlevelSet hK θ c t
      obtain ⟨R_h, hRh⟩ := (isCompact_iUnion fun i : Fin d₁ ↦
        (hcomp_jc (e_cc i)).1.isCompact_filledHull).isBounded.subset_closedBall 0
      let R_big : ℝ := max (max R_t R_h) 0 + 1
      let z_big : ℂ := ((R_big : ℝ) : ℂ)
      have hz_norm : ‖z_big‖ = R_big := by
        dsimp [z_big]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hmeet : (U_hull ∩ U).Nonempty := by
        refine ⟨z_big, fun hmem ↦ ?_, hRt_sub (by
          change R_t < ‖z_big‖; rw [hz_norm]; dsimp [R_big]
          linarith [le_max_left R_t R_h, le_max_left (max R_t R_h) 0])⟩
        have hle := hRh hmem; rw [Metric.mem_closedBall, dist_zero_right, hz_norm] at hle
        dsimp [R_big] at hle; linarith [le_max_right R_t R_h, le_max_left (max R_t R_h) 0]
      obtain ⟨z_m, hz_m_Uh, hz_m_U⟩ := hmeet
      exact Subset.antisymm
        (hsub_gen U_hull U hUhull_open (isConnected_superlevelSet hK θ c ht)
          (hfr_Uhull ▸ hdisj_UE) ⟨z_m, hz_m_U, hz_m_Uh⟩)
        (hsub_gen U U_hull (isOpen_superlevelSet hK θ c t) hUhull_conn
          ((frontier_superlevelSet_eq hK θ c ht) ▸ hdisj_UhU) ⟨z_m, hz_m_Uh, hz_m_U⟩)
    rw [sphericalSuperlevelSet_def]; ext x; induction x using OnePoint.rec <;> simp [D_dom, hU_eq]
  have hD₁_fjd : Topology.IsFiniteJordanDomain (sphericalSuperlevelSet K θ c t) d₁ :=
    hD_dom_eq ▸ hD_dom_fjd
  have hD₂_fjd : Topology.IsFiniteJordanDomain (sphericalSuperlevelSet K θ c ((2 : ℝ) ^ m * t)) 1 :=
    isFiniteJordanDomain_sphericalSuperlevelSet_of_isJordanCurve hK θ c h2mt_pos hC
  let D₁ := sphericalSuperlevelSet K θ c t
  let D₂ := sphericalSuperlevelSet K θ c ((2 : ℝ) ^ m * t)
  have hmaps : MapsTo (onePointQrQuadIterate K θ c m) D₁ D₂ := by
    intro x hx; induction x using OnePoint.rec with
    | infty => simp [D₂]
    | coe w =>
      have hw : t < qrGreen K θ c w := by simpa [D₁] using hx
      simp only [D₂, onePointQrQuadIterate_coe, mem_sphericalSuperlevelSet_coe_iff,
        mem_superlevelSet_iff]
      rw [qrGreen_iterate_qrQuad' hK θ c]; exact mul_lt_mul_of_pos_left hw (by positivity)
  have hpre_D₂ : (onePointQrQuadIterate K θ c m) ⁻¹' D₂ = D₁ := by
    ext x; induction x using OnePoint.rec with
    | infty => simp [D₁, D₂]
    | coe w =>
      simp only [D₁, D₂, mem_preimage, onePointQrQuadIterate_coe,
        mem_sphericalSuperlevelSet_coe_iff, mem_superlevelSet_iff, qrGreen_iterate_qrQuad' hK θ c]
      exact ⟨fun h ↦ lt_of_mul_lt_mul_left h (by positivity),
        fun h ↦ mul_lt_mul_of_pos_left h (by positivity)⟩
  let f : ↥D₁ → ↥D₂ := fun z ↦ ⟨onePointQrQuadIterate K θ c m z.1, hmaps z.2⟩
  have hf_cont : Continuous f :=
    ((continuous_onePointQrQuadIterate hK θ c m).comp continuous_subtype_val).subtype_mk _
  have hf_prop : IsProperMap f := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hf_cont, fun K_sub hK_sub ↦ ?_⟩
    have hcomp_big : IsCompact
        ((onePointQrQuadIterate K θ c m) ⁻¹' (Subtype.val '' K_sub)) :=
      (isProperMap_onePointQrQuadIterate hK θ c m).isCompact_preimage
        (hK_sub.image continuous_subtype_val)
    have himg_eq : Subtype.val '' (f ⁻¹' K_sub) =
        (onePointQrQuadIterate K θ c m) ⁻¹' (Subtype.val '' K_sub) := by
      ext x
      simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨hx1, h2⟩ ↦ ⟨hmaps hx1, h2⟩,
        fun ⟨h2, hk⟩ ↦ ⟨hpre_D₂ ▸ h2, hk⟩⟩
    exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (himg_eq ▸ hcomp_big)
  have hf_surj : Function.Surjective f := fun w ↦ by
    obtain ⟨x, hx⟩ := surjective_onePointQrQuadIterate hK θ c m w.1
    have hxD₁ : x ∈ D₁ := by rw [← hpre_D₂, mem_preimage, hx]; exact w.2
    exact ⟨⟨x, hxD₁⟩, Subtype.ext hx⟩
  have hpow_z : ∀ z : ↥D₁, ∃ e : ℕ, IsLocalPowerAt f z e := by
    intro z; rcases z with ⟨x, hx⟩
    induction x using OnePoint.rec with
    | infty =>
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨1, isLocalPowerAt_restrict_open hD₁_fjd.isOpen hD₂_fjd.isOpen hmaps ?_⟩
        rw [onePointQrQuadIterate_zero]
        exact isLocalPowerAt_id_one OnePoint.invChart (by rw [OnePoint.invChart_source]; simp)
      · refine ⟨2 ^ m, isLocalPowerAt_restrict_open hD₁_fjd.isOpen hD₂_fjd.isOpen hmaps ?_⟩
        exact isLocalPowerAt_onePointQrQuadIterate_infty hK θ c (Nat.pos_of_ne_zero hm0)
    | coe w =>
      have hex_w : ∃ e : ℕ, IsLocalPowerAt ((qrQuad K θ c)^[m]) w e := by
        by_cases hex0 : ∃ j < m, (qrQuad K θ c)^[j] w = 0
        · rcases hnonper with hno | hnp
          · exact absurd hex0 (by push Not; exact hno w (by simpa [D₁] using hx))
          · exact ⟨2, (isLocalPowerAt_iterate_qrQuad hK θ c m w).2 hnp hex0⟩
        · push Not at hex0
          exact ⟨1, (isLocalPowerAt_iterate_qrQuad hK θ c m w).1 hex0⟩
      obtain ⟨e, he⟩ := hex_w
      exact ⟨e, isLocalPowerAt_restrict_open hD₁_fjd.isOpen hD₂_fjd.isOpen hmaps
        (isLocalPowerAt_onePointQrQuadIterate_coe hK θ c m he)⟩
  have hfin_fib : ∀ w : ↥D₂, (f ⁻¹' {w}).Finite := by
    intro w; rcases w with ⟨y, hy⟩
    induction y using OnePoint.rec with
    | infty =>
      refine (finite_singleton (⟨∞, by simp [D₁]⟩ : ↥D₁)).subset fun z hz ↦ ?_
      rw [mem_singleton_iff]; apply Subtype.ext
      have hval : onePointQrQuadIterate K θ c m z.1 = ∞ := congrArg Subtype.val hz
      rcases z with ⟨x, hx⟩
      induction x using OnePoint.rec with
      | infty => rfl
      | coe u => simp at hval
    | coe y₀ =>
      refine ((preimage_iterate_qrQuad_finite hK θ c m y₀).image
        (fun u ↦ if hu : (OnePoint.some u : OnePoint ℂ) ∈ D₁ then
          (⟨OnePoint.some u, hu⟩ : ↥D₁) else ⟨∞, by simp [D₁]⟩)).subset fun z hz ↦ ?_
      have hval : onePointQrQuadIterate K θ c m z.1 = OnePoint.some y₀ := congrArg Subtype.val hz
      rcases z with ⟨x, hx⟩
      induction x using OnePoint.rec with
      | infty => simp at hval
      | coe u =>
        have hu_pre : u ∈ ((qrQuad K θ c)^[m]) ⁻¹' {y₀} :=
          OnePoint.coe_injective (by simpa using hval)
        exact ⟨u, hu_pre, by simp [hx]⟩
  have hdeg_sum : ∀ w : ↥D₂,
      ∑ z ∈ (hfin_fib w).toFinset, Topology.localDegreeAt f z = 2 ^ m := by
    intro w; rcases w with ⟨y, hy⟩
    induction y using OnePoint.rec with
    | infty =>
      have hset : (hfin_fib ⟨∞, hy⟩).toFinset = {⟨∞, by simp [D₁]⟩} := by
        ext z; simp only [Finite.mem_toFinset, mem_preimage, mem_singleton_iff, Subtype.ext_iff]
        rcases z with ⟨x, hx⟩
        induction x using OnePoint.rec with
        | infty => simp [f]
        | coe u => simp [f]
      rw [hset, Finset.sum_singleton]
      by_cases hm0 : m = 0
      · subst hm0
        have hp1 : IsLocalPowerAt f ⟨∞, by simp [D₁]⟩ 1 := by
          refine isLocalPowerAt_restrict_open hD₁_fjd.isOpen hD₂_fjd.isOpen hmaps ?_
          rw [onePointQrQuadIterate_zero]
          exact isLocalPowerAt_id_one OnePoint.invChart (by rw [OnePoint.invChart_source]; simp)
        rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hp1]; simp
      · have hpm : IsLocalPowerAt f ⟨∞, by simp [D₁]⟩ (2 ^ m) :=
          isLocalPowerAt_restrict_open hD₁_fjd.isOpen hD₂_fjd.isOpen hmaps
            (isLocalPowerAt_onePointQrQuadIterate_infty hK θ c (Nat.pos_of_ne_zero hm0))
        exact Topology.localDegreeAt_eq_of_isLocalPowerAt hpm
    | coe y₀ =>
      let φ_u : ℂ → ↥D₁ := fun u ↦
        if hu : (OnePoint.some u : OnePoint ℂ) ∈ D₁ then (⟨OnePoint.some u, hu⟩ : ↥D₁)
        else ⟨∞, by simp [D₁]⟩
      have hfin_eq : (hfin_fib ⟨OnePoint.some y₀, hy⟩).toFinset =
          (preimage_iterate_qrQuad_finite hK θ c m y₀).toFinset.image φ_u := by
        ext z
        simp only [Finite.mem_toFinset, mem_preimage, mem_singleton_iff, Finset.mem_image, φ_u]
        rcases z with ⟨x, hx⟩
        induction x using OnePoint.rec with
        | infty =>
          simp only [f, onePointQrQuadIterate_infty, Subtype.mk.injEq, OnePoint.infty_ne_coe,
            false_iff, not_exists, not_and]
          intro u hu_eq
          have huD₁ : (OnePoint.some u : OnePoint ℂ) ∈ D₁ :=
            hpre_D₂ ▸ (by simpa [D₂, hu_eq] using hy)
          simp [huD₁]
        | coe u =>
          simp only [f, onePointQrQuadIterate_coe, Subtype.mk.injEq, OnePoint.coe_eq_coe]
          refine ⟨fun h ↦ ⟨u, h, by simp [hx]⟩, ?_⟩
          rintro ⟨v, hv, hvu⟩
          have hvU : (OnePoint.some v : OnePoint ℂ) ∈ D₁ := by
            simp only [D₁, mem_sphericalSuperlevelSet_coe_iff, mem_superlevelSet_iff]
            have hyU : (2 : ℝ) ^ m * t < qrGreen K θ c y₀ := by simpa [D₂] using hy
            rw [← hv, qrGreen_iterate_qrQuad' hK θ c] at hyU
            exact lt_of_mul_lt_mul_left hyU (by positivity)
          simp only [hvU, dite_true, Subtype.mk.injEq, OnePoint.coe_eq_coe] at hvu
          rwa [← hvu]
      have hinj_on : Set.InjOn φ_u (preimage_iterate_qrQuad_finite hK θ c m y₀).toFinset := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hu₁U : (OnePoint.some u₁ : OnePoint ℂ) ∈ D₁ := by
          simp only [D₁, mem_sphericalSuperlevelSet_coe_iff, mem_superlevelSet_iff]
          have hyU : (2 : ℝ) ^ m * t < qrGreen K θ c y₀ := by simpa [D₂] using hy
          have h1 : (qrQuad K θ c)^[m] u₁ = y₀ := by simpa using hu₁
          rw [← h1, qrGreen_iterate_qrQuad' hK θ c] at hyU
          exact lt_of_mul_lt_mul_left hyU (by positivity)
        have hu₂U : (OnePoint.some u₂ : OnePoint ℂ) ∈ D₁ := by
          simp only [D₁, mem_sphericalSuperlevelSet_coe_iff, mem_superlevelSet_iff]
          have hyU : (2 : ℝ) ^ m * t < qrGreen K θ c y₀ := by simpa [D₂] using hy
          have h2 : (qrQuad K θ c)^[m] u₂ = y₀ := by simpa using hu₂
          rw [← h2, qrGreen_iterate_qrQuad' hK θ c] at hyU
          exact lt_of_mul_lt_mul_left hyU (by positivity)
        simp only [φ_u, hu₁U, hu₂U, dite_true, Subtype.mk.injEq, OnePoint.coe_eq_coe] at heq
        exact heq
      rw [hfin_eq, Finset.sum_image hinj_on]
      have hcongr_deg :
          ∑ u ∈ (preimage_iterate_qrQuad_finite hK θ c m y₀).toFinset,
            Topology.localDegreeAt f (φ_u u) =
          ∑ u ∈ (preimage_iterate_qrQuad_finite hK θ c m y₀).toFinset,
            Topology.localDegreeAt ((qrQuad K θ c)^[m]) u := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huU_set : u ∈ superlevelSet K θ c t := by
          rw [mem_superlevelSet_iff]
          have hyU : (2 : ℝ) ^ m * t < qrGreen K θ c y₀ := by simpa [D₂] using hy
          have h1 : (qrQuad K θ c)^[m] u = y₀ := by simpa using hu
          rw [← h1, qrGreen_iterate_qrQuad' hK θ c] at hyU
          exact lt_of_mul_lt_mul_left hyU (by positivity)
        have huU : (OnePoint.some u : OnePoint ℂ) ∈ D₁ := by simpa [D₁] using huU_set
        have hφu : φ_u u = ⟨OnePoint.some u, huU⟩ := by simp [φ_u, huU]
        rw [hφu]
        obtain ⟨e, he⟩ := hpow_z ⟨OnePoint.some u, huU⟩
        rw [Topology.localDegreeAt_eq_of_isLocalPowerAt he]
        have he_u : IsLocalPowerAt ((qrQuad K θ c)^[m]) u e := by
          have hex_u : ∃ e' : ℕ, IsLocalPowerAt ((qrQuad K θ c)^[m]) u e' := by
            by_cases hex0 : ∃ j < m, (qrQuad K θ c)^[j] u = 0
            · rcases hnonper with hno | hnp
              · exact absurd hex0 (by push Not; exact hno u huU_set)
              · exact ⟨2, (isLocalPowerAt_iterate_qrQuad hK θ c m u).2 hnp hex0⟩
            · push Not at hex0
              exact ⟨1, (isLocalPowerAt_iterate_qrQuad hK θ c m u).1 hex0⟩
          obtain ⟨e', he'⟩ := hex_u
          have hf_e' : IsLocalPowerAt f ⟨OnePoint.some u, huU⟩ e' :=
            isLocalPowerAt_restrict_open hD₁_fjd.isOpen hD₂_fjd.isOpen hmaps
              (isLocalPowerAt_onePointQrQuadIterate_coe hK θ c m he')
          have heq_exp : e' = e := he'.unique (by rwa [he.unique hf_e'])
          exact heq_exp ▸ he'
        exact (Topology.localDegreeAt_eq_of_isLocalPowerAt he_u).symm
      rw [hcongr_deg]
      have hy_hyp : (∀ j < m, (qrQuad K θ c)^[j + 1] 0 ≠ y₀) ∨
          (∀ k ≥ 1, (qrQuad K θ c)^[k] 0 ≠ 0) :=
        hnonper.imp_left fun hno j hj heq ↦ by
          have h0U : 0 ∈ superlevelSet K θ c t := by
            rw [mem_superlevelSet_iff]
            have hyU : (2 : ℝ) ^ m * t < qrGreen K θ c y₀ := by simpa [D₂] using hy
            rw [← heq, qrGreen_iterate_qrQuad' hK θ c] at hyU
            have hpow_le : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ m :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have h1 : (2 : ℝ) ^ (j + 1) * qrGreen K θ c 0 ≤ (2 : ℝ) ^ m * qrGreen K θ c 0 :=
              mul_le_mul_of_nonneg_right hpow_le (qrGreen_nonneg hK θ c 0)
            have h2 : (2 : ℝ) ^ m * t < (2 : ℝ) ^ m * qrGreen K θ c 0 := lt_of_lt_of_le hyU h1
            exact lt_of_mul_lt_mul_left h2 (by positivity)
          exact hno 0 h0U 0 (by omega) rfl
      exact sum_localDegreeAt_iterate_qrQuad hK θ c m y₀ hy_hyp
  have hbranch_fin : {z : ↥D₁ | 1 < Topology.localDegreeAt f z}.Finite := by
    let S_crit : Set ↥D₁ := {⟨∞, by simp [D₁]⟩} ∪
      ⋃ (j ∈ Finset.range m), (Subtype.val : ↥D₁ → OnePoint ℂ) ⁻¹'
        (OnePoint.some '' (((qrQuad K θ c)^[j]) ⁻¹' {0}))
    have hScrit_fin : S_crit.Finite :=
      (finite_singleton _).union ((Finset.finite_toSet _).biUnion fun j _ ↦
        ((preimage_iterate_qrQuad_finite hK θ c j 0).image OnePoint.some).preimage
          Subtype.val_injective.injOn)
    refine hScrit_fin.subset fun z hz ↦ ?_
    change 1 < Topology.localDegreeAt f z at hz
    rcases z with ⟨x, hx⟩
    induction x using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe w =>
      right; simp only [mem_iUnion, mem_preimage, mem_image, mem_singleton_iff,
        OnePoint.coe_eq_coe, exists_eq_right, Finset.mem_range]
      by_contra hno0; push Not at hno0
      have hpow1_w : IsLocalPowerAt ((qrQuad K θ c)^[m]) w 1 :=
        (isLocalPowerAt_iterate_qrQuad hK θ c m w).1 hno0
      have hf1 : IsLocalPowerAt f ⟨OnePoint.some w, hx⟩ 1 :=
        isLocalPowerAt_restrict_open hD₁_fjd.isOpen hD₂_fjd.isOpen hmaps
          (isLocalPowerAt_onePointQrQuadIterate_coe hK θ c m hpow1_w)
      rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hf1] at hz
      omega
  have hrh := Topology.riemannHurwitz_jordanDomain hD₁_fjd hD₂_fjd (Nat.one_le_two_pow)
    hf_cont hf_prop hf_surj hpow_z hfin_fib hdeg_sum hbranch_fin
  have h2m_cast : (((2 ^ m : ℕ) : ℤ)) * ((2 : ℤ) - ((1 : ℕ) : ℤ)) = ((2 ^ m : ℕ) : ℤ) := by
    norm_num
  rw [h2m_cast] at hrh
  exact ⟨hfin_cc, fun cc ↦ (hcomp_jc cc).1, hD₁_fjd, hbranch_fin, hrh⟩

/-! ### 2. Equipotential Jordan Curves Above the Critical Level and Lemma 4.5 -/

/-- Whenever $G_{K,\theta,c}(0) < t$ (with $t > 0$), $E_{K,\theta,c}(t)$ is a single Jordan curve,
connected, and $U_{K,\theta,c}(t) \cup \{\infty\}$ is simply connected. -/
theorem equipotentialSet_isJordanCurve_of_crit_lt {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ)
    {t : ℝ} (ht : 0 < t) (hcrit_lt : qrGreen K θ c 0 < t) :
    IsJordanCurve (equipotentialSet K θ c t) ∧
      IsConnected (equipotentialSet K θ c t) ∧
      SimplyConnectedSpace ↥(sphericalSuperlevelSet K θ c t) := by
  obtain ⟨T, hT_pos, hT_jordan⟩ := exists_isJordanCurve_equipotentialSet hK θ c
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (T / t) (by norm_num : (1 : ℝ) < 2)
  have h2mt_gt_T : T < (2 : ℝ) ^ m * t := by
    have := (div_lt_iff₀ ht).mp hm; linarith
  have hC : IsJordanCurve (equipotentialSet K θ c ((2 : ℝ) ^ m * t)) := hT_jordan _ h2mt_gt_T
  have hcrit_avoid : ∀ j < m,
      (qrQuad K θ c)^[j + 1] 0 ∉ equipotentialSet K θ c ((2 : ℝ) ^ m * t) := by
    intro j hj hmem
    change qrGreen K θ c ((qrQuad K θ c)^[j + 1] 0) = (2 : ℝ) ^ m * t at hmem
    rw [qrGreen_iterate_qrQuad' hK θ c] at hmem
    have hpow_le : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hG0_nn : 0 ≤ qrGreen K θ c 0 := qrGreen_nonneg hK θ c 0
    have h1 : (2 : ℝ) ^ (j + 1) * qrGreen K θ c 0 ≤ (2 : ℝ) ^ m * qrGreen K θ c 0 :=
      mul_le_mul_of_nonneg_right hpow_le hG0_nn
    have h2 : (2 : ℝ) ^ m * qrGreen K θ c 0 < (2 : ℝ) ^ m * t :=
      mul_lt_mul_of_pos_left hcrit_lt (by positivity)
    linarith
  have hno_crit_U : ∀ w ∈ superlevelSet K θ c t, ∀ j < m, (qrQuad K θ c)^[j] w ≠ 0 := by
    intro w hw j hj heq
    have hG : (2 : ℝ) ^ j * qrGreen K θ c w = qrGreen K θ c 0 := by
      rw [← qrGreen_iterate_qrQuad' hK θ c, heq]
    have h1 : (2 : ℝ) ^ j * t < (2 : ℝ) ^ j * qrGreen K θ c w :=
      mul_lt_mul_of_pos_left hw (by positivity)
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨hfin_cc, hcomp_jc, _, hbranch, hrh⟩ :=
    equipotential_preimage_riemannHurwitz hK θ c ht m hC hcrit_avoid (Or.inl hno_crit_U)
  let D₁ := sphericalSuperlevelSet K θ c t
  let D₂ := sphericalSuperlevelSet K θ c ((2 : ℝ) ^ m * t)
  have hmaps : MapsTo (onePointQrQuadIterate K θ c m) D₁ D₂ := by
    intro x hx; induction x using OnePoint.rec with
    | infty => simp [D₂]
    | coe w =>
      have hw : t < qrGreen K θ c w := by simpa [D₁] using hx
      simp only [D₂, onePointQrQuadIterate_coe, mem_sphericalSuperlevelSet_coe_iff,
        mem_superlevelSet_iff, qrGreen_iterate_qrQuad' hK θ c]
      exact mul_lt_mul_of_pos_left hw (by positivity)
  let f : ↥D₁ → ↥D₂ := fun z ↦ ⟨onePointQrQuadIterate K θ c m z.1, hmaps z.2⟩
  have hbranch_sub : hbranch.toFinset ⊆ {⟨∞, by simp⟩} := by
    intro z hz
    rw [hbranch.mem_toFinset] at hz
    change 1 < Topology.localDegreeAt f z at hz
    rw [Finset.mem_singleton]
    rcases z with ⟨x, hx⟩
    induction x using OnePoint.rec with
    | infty => rfl
    | coe w =>
      exfalso
      have hxU : w ∈ superlevelSet K θ c t := by simpa [D₁] using hx
      have hpow1 : IsLocalPowerAt ((qrQuad K θ c)^[m]) w 1 :=
        (isLocalPowerAt_iterate_qrQuad hK θ c m w).1 (hno_crit_U w hxU)
      have hD₁_open : IsOpen D₁ := isOpen_sphericalSuperlevelSet hK θ c t
      have hD₂_open : IsOpen D₂ := isOpen_sphericalSuperlevelSet hK θ c ((2 : ℝ) ^ m * t)
      have hf1 : IsLocalPowerAt f ⟨OnePoint.some w, hx⟩ 1 :=
        isLocalPowerAt_restrict_open hD₁_open hD₂_open hmaps
          (isLocalPowerAt_onePointQrQuadIterate_coe hK θ c m hpow1)
      rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hf1] at hz
      omega
  have hsum_le : ∑ z ∈ hbranch.toFinset, (Topology.localDegreeAt f z - 1) ≤ 2 ^ m - 1 := by
    by_cases hemp : hbranch.toFinset = ∅
    · simp [hemp]
    · have hsub_eq : hbranch.toFinset = {⟨∞, by simp⟩} :=
        Finset.Subset.antisymm hbranch_sub
          (Finset.singleton_subset_iff.mpr (by
            obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            exact Finset.mem_singleton.mp (hbranch_sub hz) ▸ hz))
      rw [hsub_eq, Finset.sum_singleton]
      by_cases hm0 : m = 0
      · subst hm0
        have hD₁_open : IsOpen D₁ := isOpen_sphericalSuperlevelSet hK θ c t
        have hD₂_open : IsOpen D₂ := isOpen_sphericalSuperlevelSet hK θ c ((2 : ℝ) ^ 0 * t)
        have hp1 : IsLocalPowerAt f ⟨∞, by simp [D₁]⟩ 1 := by
          refine isLocalPowerAt_restrict_open hD₁_open hD₂_open hmaps ?_
          rw [onePointQrQuadIterate_zero]
          exact isLocalPowerAt_id_one OnePoint.invChart (by rw [OnePoint.invChart_source]; simp)
        rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hp1]; simp
      · have hD₁_open : IsOpen D₁ := isOpen_sphericalSuperlevelSet hK θ c t
        have hD₂_open : IsOpen D₂ := isOpen_sphericalSuperlevelSet hK θ c ((2 : ℝ) ^ m * t)
        have hpm : IsLocalPowerAt f ⟨∞, by simp [D₁]⟩ (2 ^ m) :=
          isLocalPowerAt_restrict_open hD₁_open hD₂_open hmaps
            (isLocalPowerAt_onePointQrQuadIterate_infty hK θ c (Nat.pos_of_ne_zero hm0))
        rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hpm]
  have hd₁_le : @Nat.card (ConnectedComponents ↥(equipotentialSet K θ c t)) ≤ 1 := by
    change (2 : ℤ) - (@Nat.card (ConnectedComponents ↥(equipotentialSet K θ c t)) : ℤ) =
      ((2 ^ m : ℕ) : ℤ) -
        ((∑ z ∈ hbranch.toFinset, (Topology.localDegreeAt f z - 1) : ℕ) : ℤ) at hrh
    have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hd₁_pos : 1 ≤ @Nat.card (ConnectedComponents ↥(equipotentialSet K θ c t)) := by
    obtain ⟨u₀, hu₀⟩ := hC.isConnected.nonempty
    obtain ⟨z₀, hz₀⟩ := (surjective_onePointQrQuadIterate hK θ c m) (OnePoint.some u₀)
    induction z₀ using OnePoint.rec with
    | infty => simp at hz₀
    | coe w₀ =>
      have hw₀E : w₀ ∈ equipotentialSet K θ c t := by
        rw [← preimage_iterate_equipotentialSet hK θ c m t, mem_preimage]
        have hz_eq : (qrQuad K θ c)^[m] w₀ = u₀ :=
          OnePoint.coe_injective (by simpa [onePointQrQuadIterate_coe] using hz₀)
        rw [hz_eq]
        exact hu₀
      have _ : Nonempty (ConnectedComponents ↥(equipotentialSet K θ c t)) :=
        ⟨ConnectedComponents.mk ⟨w₀, hw₀E⟩⟩
      exact @Nat.card_pos _ _ hfin_cc
  have hd₁_eq : @Nat.card (ConnectedComponents ↥(equipotentialSet K θ c t)) = 1 :=
    le_antisymm hd₁_le hd₁_pos
  have _ : Subsingleton (ConnectedComponents ↥(equipotentialSet K θ c t)) :=
    (Nat.card_eq_one_iff_unique.mp hd₁_eq).1
  obtain ⟨u₀, hu₀⟩ := hC.isConnected.nonempty
  obtain ⟨z₀, hz₀⟩ := (surjective_onePointQrQuadIterate hK θ c m) (OnePoint.some u₀)
  have hw₀E : ∃ w₀ : ℂ, w₀ ∈ equipotentialSet K θ c t := by
    induction z₀ using OnePoint.rec with
    | infty => simp at hz₀
    | coe w₀ =>
      refine ⟨w₀, ?_⟩
      rw [← preimage_iterate_equipotentialSet hK θ c m t, mem_preimage]
      have hz_eq : (qrQuad K θ c)^[m] w₀ = u₀ :=
        OnePoint.coe_injective (by simpa [onePointQrQuadIterate_coe] using hz₀)
      rw [hz_eq]
      exact hu₀
  obtain ⟨w₀, hw₀E⟩ := hw₀E
  let cc₀ : ConnectedComponents ↥(equipotentialSet K θ c t) := ConnectedComponents.mk ⟨w₀, hw₀E⟩
  have hEt_eq : equipotentialSet K θ c t = Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc₀}) := by
    ext z
    simp only [mem_image, mem_preimage, mem_singleton_iff]
    exact ⟨fun hz ↦ ⟨⟨z, hz⟩, Subsingleton.elim _ _, rfl⟩, by rintro ⟨x, _, rfl⟩; exact x.2⟩
  have hEt_jc : IsJordanCurve (equipotentialSet K θ c t) := hEt_eq ▸ hcomp_jc cc₀
  exact ⟨hEt_jc, hEt_jc.isConnected,
    simplyConnectedSpace_sphericalSuperlevelSet_of_isJordanCurve hK θ c ht hEt_jc⟩

/-- **Lemma 4.5** (`\label{lem:mandel}`): If $K > 1$, $\theta \in \mathbb{R}$, and
$c \in \mathcal{M}_{K,\theta}$, then for every $t > 0$, $U_{K,\theta,c}(t) \cup \{\infty\}$ is a
simply connected subdomain of $\mathbb{C}_\infty$ and $E_{K,\theta,c}(t)$ is a single Jordan
curve (hence has one connected component). -/
theorem lemma_mandel {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ} (hc : c ∈ mandelbrotQR K θ)
    {t : ℝ} (ht : 0 < t) :
    IsJordanCurve (equipotentialSet K θ c t) ∧
      IsConnected (equipotentialSet K θ c t) ∧
      SimplyConnectedSpace ↥(sphericalSuperlevelSet K θ c t) := by
  have hG0 : qrGreen K θ c 0 = 0 := qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c hc
  exact equipotentialSet_isJordanCurve_of_crit_lt hK θ c ht (hG0 ▸ ht)

theorem isJordanCurve_equipotentialSet_of_mem_mandelbrotQR {K : ℝ} (hK : 1 < K) (θ : ℝ)
    {c : ℂ} (hc : c ∈ mandelbrotQR K θ) {t : ℝ} (ht : 0 < t) :
    IsJordanCurve (equipotentialSet K θ c t) :=
  (lemma_mandel hK θ hc ht).1

theorem isConnected_equipotentialSet_of_mem_mandelbrotQR {K : ℝ} (hK : 1 < K) (θ : ℝ)
    {c : ℂ} (hc : c ∈ mandelbrotQR K θ) {t : ℝ} (ht : 0 < t) :
    IsConnected (equipotentialSet K θ c t) :=
  (lemma_mandel hK θ hc ht).2.1

theorem simplyConnectedSpace_sphericalSuperlevelSet_of_mem_mandelbrotQR {K : ℝ} (hK : 1 < K)
    (θ : ℝ) {c : ℂ} (hc : c ∈ mandelbrotQR K θ) {t : ℝ} (ht : 0 < t) :
    SimplyConnectedSpace ↥(sphericalSuperlevelSet K θ c t) :=
  (lemma_mandel hK θ hc ht).2.2

/-! ### 3. Lemma 4.6 (`\label{lem:notmandel}`) -/

/-- Escape exponent $m = \lceil \ln(t_0 / t) / \ln 2 \rceil \in \mathbb{N}$ (`\eqref{eq:mthing}`)
for $c \notin \mathcal{M}_{K,\theta}$, $t_0 = G_{K,\theta,c}(0) > 0$, and $0 < t < t_0$. -/
@[expose] noncomputable def escapeExponent (K θ : ℝ) (c : ℂ) (t : ℝ) : ℕ :=
  Nat.ceil (Real.log (qrGreen K θ c 0 / t) / Real.log 2)

lemma escapeExponent_def (K θ : ℝ) (c : ℂ) (t : ℝ) :
    escapeExponent K θ c t = Nat.ceil (Real.log (qrGreen K θ c 0 / t) / Real.log 2) := rfl

/-- Characterization of `escapeExponent K θ c t`: $1 \le m$ and $2^{m-1} t < t_0 \le 2^m t$. -/
lemma escapeExponent_spec {K : ℝ} (_hK : 1 < K) (θ : ℝ) {c : ℂ} (_hc : c ∉ mandelbrotQR K θ)
    {t : ℝ} (ht : 0 < t) (hlt : t < qrGreen K θ c 0) :
    1 ≤ escapeExponent K θ c t ∧
      (2 : ℝ) ^ (escapeExponent K θ c t - 1) * t < qrGreen K θ c 0 ∧
      qrGreen K θ c 0 ≤ (2 : ℝ) ^ (escapeExponent K θ c t) * t := by
  let t₀ := qrGreen K θ c 0
  have ht₀_pos : 0 < t₀ := lt_trans ht hlt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio_gt1 : 1 < t₀ / t := (one_lt_div ht).mpr hlt
  have hx_pos : 0 < Real.log (t₀ / t) / Real.log 2 :=
    div_pos (Real.log_pos hratio_gt1) hlog2_pos
  set m := escapeExponent K θ c t
  have hm_ge1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr hx_pos
  have hle_m : Real.log (t₀ / t) / Real.log 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < Real.log (t₀ / t) / Real.log 2 + 1 := Nat.ceil_lt_add_one hx_pos.le
  have h_upper : t₀ ≤ (2 : ℝ) ^ m * t := by
    have h1 : Real.log (t₀ / t) ≤ (m : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hle_m
    rw [← Real.log_pow] at h1
    have h2 : t₀ / t ≤ (2 : ℝ) ^ m := by
      have hexp := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (div_pos ht₀_pos ht), Real.exp_log (by positivity)] at hexp
    exact (div_le_iff₀ ht).mp h2
  have h_lower : (2 : ℝ) ^ (m - 1) * t < t₀ := by
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - (1 : ℕ) := Nat.cast_sub hm_ge1
    rw [Nat.cast_one] at hcast
    have h1 : ((m - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (t₀ / t) := by
      rw [hcast]
      exact (lt_div_iff₀ hlog2_pos).mp (by linarith)
    rw [← Real.log_pow] at h1
    have h2 : (2 : ℝ) ^ (m - 1) < t₀ / t := by
      have hexp := Real.exp_lt_exp.mpr h1
      rwa [Real.exp_log (by positivity), Real.exp_log (div_pos ht₀_pos ht)] at hexp
    exact (lt_div_iff₀ ht).mp h2
  exact ⟨hm_ge1, h_lower, h_upper⟩

/-- **Lemma 4.6 (first part, $t \ge t_0$)** (`\label{lem:notmandel}`): If
$c \notin \mathcal{M}_{K,\theta}$
and $t_0 = G_{K,\theta,c}(0) > 0$, then for every $t \ge t_0$, $U_{K,\theta,c}(t) \cup \{\infty\}$
is simply connected and $E_{K,\theta,c}(t)$ is connected (has one component). -/
theorem lemma_notmandel_ge {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ} (hc : c ∉ mandelbrotQR K θ)
    {t : ℝ} (ht_ge : qrGreen K θ c 0 ≤ t) :
    IsConnected (equipotentialSet K θ c t) ∧
      SimplyConnectedSpace ↥(sphericalSuperlevelSet K θ c t) := by
  have ht₀_pos : 0 < qrGreen K θ c 0 := by
    apply qrGreen_pos_of_mem_escapingSet hK θ c
    rw [← compl_compl (escapingSet _), ← boundedOrbitSet_qrQuad_eq_compl hK θ c]
    exact hc
  rcases lt_or_eq_of_le ht_ge with hgt | rfl
  · obtain ⟨_, hconn, hsc⟩ :=
      equipotentialSet_isJordanCurve_of_crit_lt hK θ c (lt_trans ht₀_pos hgt) hgt
    exact ⟨hconn, hsc⟩
  · set t₀ := qrGreen K θ c 0
    let tk : ℕ → ℝ := fun k ↦ t₀ + 1 / ((k : ℝ) + 1)
    have htk_gt : ∀ k : ℕ, t₀ < tk k := fun k ↦ by
      dsimp [tk]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have htk_anti : Antitone tk := fun a b hab ↦ by
      dsimp [tk]
      have hcast : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (a : ℝ) + 1) hcast]
    have hU_union : sphericalSuperlevelSet K θ c t₀ =
        ⋃ k : ℕ, sphericalSuperlevelSet K θ c (tk k) := by
      ext x; induction x using OnePoint.rec with
      | infty => simp
      | coe z =>
        simp only [mem_sphericalSuperlevelSet_coe_iff, mem_superlevelSet_iff, mem_iUnion]
        refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ lt_trans (htk_gt k) hk⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
        exact ⟨k, by dsimp [tk]; linarith⟩
    have hdir : Directed (· ⊆ ·) fun k : ℕ ↦ sphericalSuperlevelSet K θ c (tk k) := by
      intro a b
      refine ⟨max a b, ?_, ?_⟩
      · intro x hx; induction x using OnePoint.rec with
        | infty => simp
        | coe z =>
          have hle := htk_anti (le_max_left a b)
          simp only [mem_sphericalSuperlevelSet_coe_iff, mem_superlevelSet_iff] at hx ⊢
          linarith
      · intro x hx; induction x using OnePoint.rec with
        | infty => simp
        | coe z =>
          have hle := htk_anti (le_max_right a b)
          simp only [mem_sphericalSuperlevelSet_coe_iff, mem_superlevelSet_iff] at hx ⊢
          linarith
    have hsc_t₀ : SimplyConnectedSpace ↥(sphericalSuperlevelSet K θ c t₀) := by
      rw [hU_union]
      exact simplyConnectedSpace_iUnion_of_directed_isOpen hdir
        (fun k ↦ isOpen_sphericalSuperlevelSet hK θ c (tk k))
        (fun k ↦ (equipotentialSet_isJordanCurve_of_crit_lt hK θ c
          (lt_trans ht₀_pos (htk_gt k)) (htk_gt k)).2.2)
    let Fk : ℕ → Set ℂ := fun k ↦ filledHull (equipotentialSet K θ c (tk k))
    have hFk_jc : ∀ k : ℕ, IsJordanCurve (equipotentialSet K θ c (tk k)) := fun k ↦
      (equipotentialSet_isJordanCurve_of_crit_lt hK θ c
        (lt_trans ht₀_pos (htk_gt k)) (htk_gt k)).1
    have hFk_eq : ∀ k : ℕ, Fk k = (superlevelSet K θ c (tk k))ᶜ := fun k ↦ by
      rw [superlevelSet_eq_jordanOutside_of_isJordanCurve hK θ c
        (lt_trans ht₀_pos (htk_gt k)) (hFk_jc k), TauCeti.jordanOutside_def, compl_compl]
    have hF_inter : (⋂ k : ℕ, Fk k) = (superlevelSet K θ c t₀)ᶜ := by
      ext z; simp only [mem_iInter, hFk_eq, mem_compl_iff, mem_superlevelSet_iff, not_lt]
      refine ⟨fun hz ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun hz k ↦ le_trans hz (htk_gt k).le⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      linarith [hz k, show tk k = t₀ + 1 / ((k : ℝ) + 1) from rfl]
    have hFk_conn : ∀ k : ℕ, IsConnected (Fk k) := fun k ↦ by
      dsimp [Fk]
      rw [← (hFk_jc k).closure_jordanInside]
      exact (hFk_jc k).isConnected_jordanInside.closure
    have hF_conn : IsConnected (superlevelSet K θ c t₀)ᶜ := by
      rw [← hF_inter]
      refine TauCeti.isConnected_iInter_of_directed
        (fun a b ↦ ⟨max a b,
          by rw [hFk_eq, hFk_eq]; exact compl_subset_compl.mpr fun z hz ↦
            lt_of_le_of_lt (htk_anti (le_max_left a b)) hz,
          by rw [hFk_eq, hFk_eq]; exact compl_subset_compl.mpr fun z hz ↦
            lt_of_le_of_lt (htk_anti (le_max_right a b)) hz⟩)
        (fun k ↦ (hFk_conn k).nonempty)
        (fun k ↦ (hFk_jc k).isCompact_filledHull)
        (fun k ↦ (hFk_conn k).isPreconnected)
    have hfr_conn : IsConnected (frontier (superlevelSet K θ c t₀)ᶜ) :=
      Topology.isConnected_frontier_of_compact_connected_compl
        ((isCompact_closedBall (0 : ℂ)
          (exists_radius_subset_superlevelSet hK θ c t₀).choose).of_isClosed_subset
          (isOpen_superlevelSet hK θ c t₀).isClosed_compl
          fun z hz ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
            exact hz ((exists_radius_subset_superlevelSet hK θ c t₀).choose_spec.2 hgt))
        hF_conn (by rw [compl_compl]; exact isConnected_superlevelSet hK θ c ht₀_pos)
    rw [frontier_compl, frontier_superlevelSet_eq hK θ c ht₀_pos] at hfr_conn
    exact ⟨hfr_conn, hsc_t₀⟩


end Papers.arxiv_2408_11256
