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


public import Papers.arxiv_2402_16381.NormalFormsHelpers
import Mathlib.LinearAlgebra.Basis.Fin
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# O'Neill's Classification of Self-Adjoint Operators on Lorentzian Vector Spaces
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16381

open Module

section ClassificationProofs

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private lemma exists_a2NormalForm_of_nilpotent_two (g : LinearMap.BilinForm ℝ V)
    (hgSymm : g.IsSymm) (hgNd : g.Nondegenerate) (hgSig : _root_.sigNeg g.toQuadraticMap = 1)
    (f : V →ₗ[ℝ] V) (hf : ∀ u v, g (f u) v = g u (f v))
    (lam : ℝ) (hker1 : Module.finrank ℝ (LinearMap.ker (f - lam • LinearMap.id)) = 1)
    (hT2 : (f - lam • LinearMap.id) ^ 2 = 0)
    (hT1 : (f - lam • LinearMap.id) ^ 1 ≠ 0) : IsA2NormalForm g f := by
  let T := f - lam • LinearMap.id
  have hTSymm : ∀ u v, g (T u) v = g u (T v) := fun u v => by
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hf u v]
  obtain ⟨z, hz⟩ : ∃ z : V, T z ≠ 0 := by by_contra! h; apply hT1; ext v; simpa [T] using h v
  let e₀ := T z
  have hT2' : T * T = 0 := by simpa [sq, T] using hT2
  have hTe₀ : T e₀ = 0 := congrFun (congrArg DFunLike.coe hT2') z
  have he₀_null : g e₀ e₀ = 0 := by
    calc g e₀ e₀ = g z (T (T z)) := hTSymm z (T z)
      _ = 0 := by rw [show T (T z) = 0 from hTe₀, map_zero]
  let r := g e₀ z
  have hr0 : r ≠ 0 := by
    intro hr
    have hker_eq : LinearMap.ker T = Submodule.span ℝ {e₀} :=
      (Submodule.eq_of_le_of_finrank_le
        (Submodule.span_le.mpr (by simpa [LinearMap.mem_ker] using hTe₀))
        (by rw [finrank_span_singleton hz, hker1])).symm
    have hall : ∀ w : V, g e₀ w = 0 := fun w => by
      have hTw : T w ∈ LinearMap.ker T := by
        rw [LinearMap.mem_ker]; exact congrFun (congrArg DFunLike.coe hT2') w
      rw [hker_eq] at hTw; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hTw
      calc g e₀ w = g z (T w) := hTSymm z w
        _ = g z (c • e₀) := by rw [← hc]
        _ = 0 := by simp [hgSymm.eq z e₀, show g e₀ z = 0 from hr]
    exact hz (hgNd.1 e₀ hall)
  let ε : ℝ := if 0 < r then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by by_cases h : 0 < r <;> simp [ε, h]
  have hεr_pos : 0 < ε * r := by
    by_cases h : 0 < r
    · simp [ε, h]
    · have hr_neg : r < 0 := lt_of_le_of_ne (not_lt.mp h) hr0
      have h1_neg : (-1 : ℝ) < 0 := by norm_num
      simpa [ε, h] using mul_pos_of_neg_of_neg h1_neg hr_neg
  have hε_sq : ε ^ 2 = 1 := by rcases hε with h1 | h1 <;> simp [h1]
  let α₀ := Real.sqrt (ε * r)
  have hα₀_pos : 0 < α₀ := Real.sqrt_pos.mpr hεr_pos
  have hα₀_sq : α₀ ^ 2 = ε * r := Real.sq_sqrt hεr_pos.le
  let e := (ε / α₀) • e₀; let eb := α₀⁻¹ • (z - (g z z / (2 * r)) • e₀)
  have hee : g e e = 0 := by simp [e, he₀_null]
  have heb : g eb eb = 0 := by
    have hze₀ : g z e₀ = r := hgSymm.eq e₀ z ▸ rfl
    have he₀z : g e₀ z = r := rfl
    dsimp only [eb]
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      he₀_null, hze₀, he₀z, mul_zero, sub_zero]
    calc α₀⁻¹ * (α₀⁻¹ * (g z z - g z z / (2 * r) * r) - g z z / (2 * r) * (α₀⁻¹ * r))
        = α₀⁻¹ ^ 2 * (g z z - (g z z / (2 * r) * r + g z z / (2 * r) * r)) := by ring
      _ = 0 := by
          rw [show g z z / (2 * r) * r + g z z / (2 * r) * r = g z z by field_simp; ring,
            sub_self, mul_zero]
  have heeb : g e eb = 1 := by
    have he₀z : g e₀ z = r := rfl
    dsimp only [e, eb]
    simp only [map_smul, map_sub, LinearMap.smul_apply, smul_eq_mul, he₀_null, he₀z,
      mul_zero, sub_zero]
    calc α₀⁻¹ * (ε / α₀ * r) = (ε * r) / α₀ ^ 2 := by ring
      _ = α₀ ^ 2 / α₀ ^ 2 := by rw [hα₀_sq]
      _ = 1 := div_self (sq_pos_of_pos hα₀_pos).ne'
  have hfe : f e = lam • e := sub_eq_zero.mp (by
    change T ((ε / α₀) • e₀) = 0; rw [map_smul, hTe₀, smul_zero])
  have hTeb : T eb = ε • e := by
    change T (α₀⁻¹ • (z - (g z z / (2 * r)) • e₀)) = ε • ((ε / α₀) • e₀)
    rw [map_smul, map_sub, map_smul, show T z = e₀ from rfl, hTe₀, smul_zero, sub_zero, smul_smul]
    congr 1; calc α₀⁻¹ = (ε ^ 2) / α₀ := by rw [hε_sq]; ring
      _ = ε * (ε / α₀) := by ring
  have hfeb : f eb = ε • e + lam • eb := by
    rw [← hTeb]
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_add_cancel]
  obtain ⟨hwli, hWNd, hWSig⟩ := witt_plane_props g hgSymm hgSig hee heb heeb
  have h1 : e ∈ Submodule.span ℝ (Set.range ![e, eb]) := Submodule.subset_span ⟨0, rfl⟩
  have h2 : eb ∈ Submodule.span ℝ (Set.range ![e, eb]) := Submodule.subset_span ⟨1, rfl⟩
  have h1' : ε • e ∈ Submodule.span ℝ (Set.range ![e, eb]) := Submodule.smul_mem _ ε h1
  have h2' : lam • eb ∈ Submodule.span ℝ (Set.range ![e, eb]) := Submodule.smul_mem _ lam h2
  have hWinv := witt2_span_invariant f e eb (by rw [hfe]; exact Submodule.smul_mem _ lam h1)
    (by rw [hfeb]; exact Submodule.add_mem _ h1' h2')
  obtain ⟨hn2, u, α, hli, hsp, huu, huw, hfu⟩ :=
    extend_lorentz_block g hgSymm hgNd hgSig f hf ![e, eb] hwli hWinv hWNd hWSig
  exact ⟨hn2, u, e, eb, α, lam, ε, hε, hli, hsp, huu,
    fun i => ⟨huw i 0, huw i 1⟩, hee, heb, heeb, hfu, hfe, hfeb⟩

private lemma exists_a3NormalForm_of_nilpotent_three (g : LinearMap.BilinForm ℝ V)
    (hgSymm : g.IsSymm) (hgNd : g.Nondegenerate) (hgSig : _root_.sigNeg g.toQuadraticMap = 1)
    (f : V →ₗ[ℝ] V) (hf : ∀ u v, g (f u) v = g u (f v))
    (lam : ℝ) (hT3 : (f - lam • LinearMap.id) ^ 3 = 0)
    (hT2 : (f - lam • LinearMap.id) ^ 2 ≠ 0) : IsA3NormalForm g f := by
  let T := f - lam • LinearMap.id
  have hTSymm : ∀ u v, g (T u) v = g u (T v) := fun u v => by
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hf u v]
  obtain ⟨z, hz⟩ : ∃ z : V, (T ^ 2) z ≠ 0 := by by_contra! h; apply hT2; ext v; exact h v
  let e₀ := (T ^ 2) z; let f₁ := T z
  have hTf₁ : T f₁ = e₀ := by simp [f₁, e₀, sq]
  have hT3' : T * (T * T) = 0 := by simpa [pow_three, T] using hT3
  have hTe₀ : T e₀ = 0 := congrFun (congrArg DFunLike.coe hT3') z
  have he₀_null : g e₀ e₀ = 0 := by
    calc g e₀ e₀ = g f₁ (T (T f₁)) := by rw [← hTf₁, hTSymm]
      _ = 0 := by rw [hTf₁, hTe₀, map_zero]
  have he₀f₁ : g e₀ f₁ = 0 := by
    calc g e₀ f₁ = g (T z) e₀ := by rw [← hTf₁, hTSymm f₁ f₁, hTf₁]
      _ = 0 := by rw [hTSymm z e₀, hTe₀, map_zero]
  have hf₁e₀ : g f₁ e₀ = 0 := hgSymm.eq e₀ f₁ ▸ he₀f₁
  have hf₁_eq : g f₁ f₁ = g e₀ z := by
    calc g f₁ f₁ = g (T z) f₁ := rfl
      _ = g z (T f₁) := hTSymm z f₁
      _ = g e₀ z := by rw [hTf₁, hgSymm.eq z e₀]
  have he₀f₁_li : LinearIndependent ℝ ![e₀, f₁] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have h0v : ![e₀, f₁] 0 = e₀ := rfl; have h1v : ![e₀, f₁] 1 = f₁ := rfl
    rw [Fin.sum_univ_two, h0v, h1v] at hc
    have hc1 : c 1 = 0 := by
      have h := congrArg T hc
      simp only [map_add, map_smul, hTe₀, hTf₁, smul_zero, zero_add, map_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hz
    have hc0 : c 0 = 0 := by
      simp only [hc1, zero_smul, add_zero] at hc; exact (smul_eq_zero.mp hc).resolve_right hz
    intro i; fin_cases i <;> assumption
  have hf₁_ne : g f₁ f₁ ≠ 0 := fun h0 =>
    not_linearIndependent_of_ortho_null g hgSymm hgNd hgSig he₀_null h0 he₀f₁ he₀f₁_li
  have hf₁_pos : 0 < g f₁ f₁ := by
    rcases hf₁_ne.lt_or_gt with hneg | hpos
    · exfalso
      have hW_nonpos : ∀ w ∈ Submodule.span ℝ {e₀, f₁}, g w w ≤ 0 := fun w hw => by
        obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hw
        have hval : g (c • e₀ + d • f₁) (c • e₀ + d • f₁) = d ^ 2 * g f₁ f₁ := by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            he₀_null, he₀f₁, hf₁e₀]; ring
        rw [hval]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hneg.le
      have hle := QuadraticForm.sigPos_add_finrank_le_of_nonpos
        (Q := g.toQuadraticMap) (V := Submodule.span ℝ {e₀, f₁}) hW_nonpos
      have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate g.toQuadraticMap
        (toQuadraticMap_nondegenerate g hgSymm hgNd)
      have hdim : Module.finrank ℝ (Submodule.span ℝ {e₀, f₁}) = 2 := by
        rw [← range_fin2, finrank_span_eq_card he₀f₁_li, Fintype.card_fin]
      omega
    · exact hpos
  let α₀ := Real.sqrt (g f₁ f₁)
  have hα₀_sq : α₀ ^ 2 = g f₁ f₁ := Real.sq_sqrt hf₁_pos.le
  have hα₀_ne : α₀ ≠ 0 := (Real.sqrt_pos.mpr hf₁_pos).ne'
  let e := α₀⁻¹ • e₀; let f₂ := α₀⁻¹ • f₁; let z₂ := α₀⁻¹ • z
  have hee : g e e = 0 := by simp [e, he₀_null]
  have hef₂ : g e f₂ = 0 := by simp [e, f₂, he₀f₁]
  have hf₂e : g f₂ e = 0 := hgSymm.eq e f₂ ▸ hef₂
  have hf₂f₂ : g f₂ f₂ = 1 := by
    simp only [f₂, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [show α₀⁻¹ * (α₀⁻¹ * g f₁ f₁) = α₀⁻¹ ^ 2 * α₀ ^ 2 by rw [hα₀_sq]; ring,
      inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hα₀_ne)]
  have hez₂ : g e z₂ = 1 := by
    simp only [e, z₂, map_smul, LinearMap.smul_apply, smul_eq_mul, ← hf₁_eq]
    rw [show α₀⁻¹ * (α₀⁻¹ * g f₁ f₁) = α₀⁻¹ ^ 2 * α₀ ^ 2 by rw [hα₀_sq]; ring,
      inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hα₀_ne)]
  have hz₂e : g z₂ e = 1 := hgSymm.eq e z₂ ▸ hez₂
  have hTe : T e = 0 := by dsimp only [e]; rw [map_smul, hTe₀, smul_zero]
  let β := -(g f₂ z₂ / 2); let f₀ := f₂ + β • e
  let γ := -(g (z₂ + β • f₂) (z₂ + β • f₂) / 2); let eb := z₂ + β • f₂ + γ • e
  have hef₀ : g e f₀ = 0 := by
    simp only [f₀, map_add, map_smul, smul_eq_mul, hef₂, hee, mul_zero, add_zero]
  have hf₀e : g f₀ e = 0 := hgSymm.eq e f₀ ▸ hef₀
  have hf₀f₀ : g f₀ f₀ = 1 := by
    simp only [f₀, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hf₂f₂, hf₂e, hef₂, hee]; ring
  have heeb : g e eb = 1 := by
    simp only [eb, map_add, map_smul, smul_eq_mul, hez₂, hef₂, hee]; ring
  have hebe : g eb e = 1 := hgSymm.eq e eb ▸ heeb
  have hebf₀ : g eb f₀ = 0 := by
    have hz₂f₂ : g z₂ f₂ = g f₂ z₂ := (hgSymm.eq f₂ z₂).symm
    simp only [eb, f₀, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hz₂f₂, hz₂e, hf₂f₂, hf₂e, hef₂, hee, β]; ring
  have hf₀eb : g f₀ eb = 0 := hgSymm.eq eb f₀ ▸ hebf₀
  have hebeb : g eb eb = 0 := by
    let u := z₂ + β • f₂
    have huu : g u u = -(2 * γ) := by dsimp only [γ]; ring
    have hue : g u e = 1 := by
      simp only [u, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hz₂e, hf₂e]; ring
    have heu : g e u = 1 := hgSymm.eq u e ▸ hue
    have heb_eq : eb = u + γ • e := rfl
    rw [heb_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      huu, hue, heu, hee]; ring
  have hTf₀ : T f₀ = e := by
    simp only [f₀, f₂, e, map_add, map_smul, hTf₁, hTe, smul_zero, add_zero]
  have hTeb : T eb = f₀ := by
    simp only [eb, f₀, z₂, f₂, e, map_add, map_smul, hTf₁, hTe, smul_zero, add_zero]; rfl
  have hfe : f e = lam • e := sub_eq_zero.mp hTe
  have hff₀ : f f₀ = e + lam • f₀ := by
    rw [← hTf₀]
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_add_cancel]
  have hfeb : f eb = f₀ + lam • eb := by
    rw [← hTeb]
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_add_cancel]
  let W := Submodule.span ℝ (Set.range ![e, f₀, eb])
  have heW : e ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have hf₀W : f₀ ∈ W := Submodule.subset_span ⟨1, rfl⟩
  have hebW : eb ∈ W := Submodule.subset_span ⟨2, rfl⟩
  have hW_eq : W = Submodule.span ℝ {e, f₀, eb} := by dsimp only [W]; rw [range_fin3]
  have hWinv : ∀ w ∈ W, f w ∈ W := fun w hw => by
    rw [hW_eq] at hw
    rcases Submodule.mem_span_insert.mp hw with ⟨c₁, w', hw', rfl⟩
    obtain ⟨c₂, c₃, rfl⟩ := Submodule.mem_span_pair.mp hw'
    simp only [map_add, map_smul, hfe, hff₀, hfeb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ heW))
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ heW
        (Submodule.smul_mem _ _ hf₀W)))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ hf₀W (Submodule.smul_mem _ _ hebW))))
  have hwli : LinearIndependent ℝ ![e, f₀, eb] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have h0v : ![e, f₀, eb] 0 = e := rfl; have h1v : ![e, f₀, eb] 1 = f₀ := rfl
    have h2v : ![e, f₀, eb] 2 = eb := rfl
    rw [Fin.sum_univ_three, h0v, h1v, h2v] at hc
    have hc2 : c 2 = 0 := by simpa [hee, hef₀, heeb] using congrArg (g e) hc
    have hc1 : c 1 = 0 := by simpa [hf₀e, hf₀f₀, hf₀eb] using congrArg (g f₀) hc
    have hc0 : c 0 = 0 := by simpa [hebe, hebf₀, hebeb] using congrArg (g eb) hc
    intro i; fin_cases i <;> assumption
  have hWSymm : (g.restrict W).IsSymm := ⟨fun u v => hgSymm.eq u.1 v.1⟩
  have hWNd : (g.restrict W).Nondegenerate := by
    refine bilin_nondegenerate_of_symm (g.restrict W) hWSymm fun ⟨w, hw⟩ h => ?_
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    have hw_eq : w = c 0 • e + c 1 • f₀ + c 2 • eb := by
      simpa [Fin.sum_univ_three, add_assoc] using hc.symm
    have h3 : c 2 = 0 := by
      have h' := h ⟨e, heW⟩; change g w e = 0 at h'; rw [hw_eq] at h'
      simpa [hee, hf₀e, hebe] using h'
    have h2 : c 1 = 0 := by
      have h' := h ⟨f₀, hf₀W⟩; change g w f₀ = 0 at h'; rw [hw_eq] at h'
      simpa [hef₀, hf₀f₀, hebf₀] using h'
    have h1 : c 0 = 0 := by
      have h' := h ⟨eb, hebW⟩; change g w eb = 0 at h'; rw [hw_eq] at h'
      simpa [heeb, hf₀eb, hebeb] using h'
    ext; simp [hw_eq, h1, h2, h3]
  have hnegW : g (e - eb) (e - eb) = -2 := by
    simp only [map_sub, LinearMap.sub_apply, hee, hebeb, heeb, hebe]; ring
  have hWSig : _root_.sigNeg (g.toQuadraticMap.restrict W) = 1 :=
    sigNeg_restrict_eq_one_of_neg g hgSig (Submodule.sub_mem W heW hebW) (by rw [hnegW]; norm_num)
  obtain ⟨hn3, u, α, hli, hsp, huu, huw, hfu⟩ :=
    extend_lorentz_block g hgSymm hgNd hgSig f hf ![e, f₀, eb] hwli hWinv hWNd hWSig
  exact ⟨hn3, u, e, f₀, eb, α, lam, hli, hsp, huu,
    fun i => ⟨huw i 0, huw i 1, huw i 2⟩, hee, hebeb, hef₀, hebf₀, heeb, hf₀f₀,
    hfu, hfe, hff₀, hfeb⟩

omit [FiniteDimensional ℝ V] in
private lemma prepend_block_family {k : ℕ} (g : LinearMap.BilinForm ℝ V) (hgSymm : g.IsSymm)
    (f : V →ₗ[ℝ] V) {u₀ : V} (hu₀_norm : g u₀ u₀ = 1) {μ : ℝ} (hfu₀ : f u₀ = μ • u₀)
    (hcomp : IsCompl (Submodule.span ℝ {u₀}) (g.orthogonal (Submodule.span ℝ {u₀})))
    (hk : k ≤ Module.finrank ℝ (g.orthogonal (Submodule.span ℝ {u₀})))
    (hdim : Module.finrank ℝ (g.orthogonal (Submodule.span ℝ {u₀})) + 1 = Module.finrank ℝ V)
    (u' : Fin (Module.finrank ℝ (g.orthogonal (Submodule.span ℝ {u₀})) - k) →
      g.orthogonal (Submodule.span ℝ {u₀}))
    (α' : Fin (Module.finrank ℝ (g.orthogonal (Submodule.span ℝ {u₀})) - k) → ℝ)
    (w : Fin k → g.orthogonal (Submodule.span ℝ {u₀}))
    (hli : LinearIndependent ℝ (Sum.elim u' w))
    (hsp : Submodule.span ℝ (Set.range (Sum.elim u' w)) = ⊤)
    (huu : ∀ i j, g (u' i) (u' j) = if i = j then 1 else 0)
    (huw : ∀ i j, g (u' i) (w j) = 0)
    (hfu : ∀ i, f (u' i) = α' i • (u' i : V)) :
    ∃ (u : Fin (Module.finrank ℝ V - k) → V) (α : Fin (Module.finrank ℝ V - k) → ℝ),
      LinearIndependent ℝ (Sum.elim u (fun j => (w j : V))) ∧
      Submodule.span ℝ (Set.range (Sum.elim u (fun j => (w j : V)))) = ⊤ ∧
      (∀ i j, g (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ i j, g (u i) (w j) = 0) ∧ (∀ i, f (u i) = α i • u i) := by
  let W := Submodule.span ℝ {u₀}; let U := g.orthogonal W
  have hu₀W : u₀ ∈ W := Submodule.mem_span_singleton_self u₀
  have hu₀_orth : ∀ v ∈ U, g u₀ v = 0 := fun v hv => hgSymm.eq v u₀ ▸ hv u₀ hu₀W
  have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0] at hu₀_norm; simp at hu₀_norm
  have hsub : (Module.finrank ℝ U - k) + 1 = Module.finrank ℝ V - k := by
    change (Module.finrank ℝ (g.orthogonal (Submodule.span ℝ {u₀})) - k) + 1 =
      Module.finrank ℝ V - k
    omega
  let eFin := finCongr hsub
  let u₁ : Fin ((Module.finrank ℝ U - k) + 1) → V := Fin.cons u₀ fun j => (u' j : V)
  let α₁ : Fin ((Module.finrank ℝ U - k) + 1) → ℝ := Fin.cons μ α'
  let u : Fin (Module.finrank ℝ V - k) → V := u₁ ∘ eFin.symm
  let α : Fin (Module.finrank ℝ V - k) → ℝ := α₁ ∘ eFin.symm
  have hli₁ : LinearIndependent ℝ (Sum.elim u₁ (fun j => (w j : V))) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    rw [Fintype.sum_sum_type, Fin.sum_univ_succ] at hc
    simp only [Sum.elim_inl, Sum.elim_inr, u₁, Fin.cons_zero, Fin.cons_succ] at hc
    have hUmem : (∑ i, c (Sum.inl i.succ) • (u' i : V)) +
        ∑ j, c (Sum.inr j) • (w j : V) ∈ U :=
      Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (u' i).2)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (w j).2)
    have hc' : c (Sum.inl 0) • u₀ + ((∑ i, c (Sum.inl i.succ) • (u' i : V)) +
        ∑ j, c (Sum.inr j) • (w j : V)) = 0 := by rw [← add_assoc]; exact hc
    have hc0 : c (Sum.inl 0) = 0 :=
      (smul_eq_zero.mp (Submodule.disjoint_def.mp hcomp.disjoint _ (Submodule.smul_mem _ _ hu₀W)
        (by rw [eq_neg_of_add_eq_zero_left hc']; exact Submodule.neg_mem U hUmem))).resolve_right
        hu₀_ne
    have hU0 : (∑ i, c (Sum.inl i.succ) • u' i) + ∑ j, c (Sum.inr j) • w j = 0 := by
      apply Subtype.ext; simpa [hc0, zero_smul, zero_add, add_assoc] using hc
    have hU0' := Fintype.linearIndependent_iff.mp hli
      (Sum.elim (fun i => c (Sum.inl i.succ)) (fun j => c (Sum.inr j)))
      (by simpa [Fintype.sum_sum_type] using hU0)
    intro x; rcases x with i | j
    · refine Fin.cases hc0 (fun i' => hU0' (Sum.inl i')) i
    · exact hU0' (Sum.inr j)
  have hsp₁ : Submodule.span ℝ (Set.range (Sum.elim u₁ (fun j => (w j : V)))) = ⊤ := by
    rw [eq_top_iff]; intro v _
    obtain ⟨vW, hvW, vU, hvU, rfl⟩ := Submodule.mem_sup.mp
      (hcomp.sup_eq_top ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ V)))
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hvW
    have hvU_mem : (⟨vU, hvU⟩ : U) ∈ Submodule.span ℝ (Set.range (Sum.elim u' w)) := by
      rw [hsp]; exact Submodule.mem_top
    obtain ⟨cU, hcU⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hvU_mem
    have hvU_eq : vU = ∑ x, cU x • ((Sum.elim u' w x : U) : V) := by
      simpa using congrArg Subtype.val hcU.symm
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨Sum.inl 0, by simp [u₁]⟩)) ?_
    rw [hvU_eq]
    refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
    rcases x with i | j
    · exact Submodule.subset_span ⟨Sum.inl i.succ, by simp [u₁]⟩
    · exact Submodule.subset_span ⟨Sum.inr j, by simp⟩
  refine ⟨u, α, ?_, ?_, ?_, ?_, ?_⟩
  · convert hli₁.comp (Equiv.sumCongr eFin (Equiv.refl (Fin k))).symm (Equiv.injective _)
    ext x; rcases x with i | j <;> rfl
  · rw [← hsp₁]; congr 1; ext x
    simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, u]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩); exacts [Or.inl ⟨eFin.symm i, rfl⟩, Or.inr ⟨j, rfl⟩]
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩); exacts [Or.inl ⟨eFin i, by simp⟩, Or.inr ⟨j, rfl⟩]
  · intro i j
    obtain ⟨a, rfl⟩ := eFin.surjective i; obtain ⟨b, rfl⟩ := eFin.surjective j
    simp only [u, Function.comp_apply, Equiv.symm_apply_apply, eFin.injective.eq_iff]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j', rfl⟩
    · simp [u₁, hu₀_norm]
    · simp [u₁, hu₀_orth (u' j') (u' j').2, (Fin.succ_ne_zero j').symm]
    · simp [u₁, hgSymm.eq (u' i') u₀, hu₀_orth (u' i') (u' i').2, Fin.succ_ne_zero i']
    · simpa [u₁, Fin.succ_inj] using huu i' j'
  · intro i j
    obtain ⟨a, rfl⟩ := eFin.surjective i
    simp only [u, Function.comp_apply, Equiv.symm_apply_apply]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i', rfl⟩
    · simp [u₁, hu₀_orth (w j) (w j).2]
    · exact huw i' j
  · intro i
    obtain ⟨a, rfl⟩ := eFin.surjective i
    simp only [u, α, Function.comp_apply, Equiv.symm_apply_apply]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i', rfl⟩
    · exact hfu₀
    · exact hfu i'

private lemma prepend_spacelike_eigenvector (g : LinearMap.BilinForm ℝ V) (hgSymm : g.IsSymm)
    (f : V →ₗ[ℝ] V) (hf : ∀ u v, g (f u) v = g u (f v))
    {u₀ : V} (hu₀_norm : g u₀ u₀ = 1) {μ : ℝ} (hfu₀ : f u₀ = μ • u₀)
    (hU_pos : 0 < Module.finrank ℝ (g.orthogonal (Submodule.span ℝ {u₀}))) :
    let W := Submodule.span ℝ {u₀}; let U := g.orthogonal W
    have hUinv : ∀ u ∈ U, f u ∈ U := fun u hu w hw => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hgSymm.eq u₀ (f u), hf u u₀, hfu₀, map_smul, smul_eq_mul, hgSymm.eq u u₀,
        hu u₀ (Submodule.mem_span_singleton_self u₀), mul_zero, mul_zero]
    let gU := g.restrict U; let fU := f.restrict hUinv
    (IsDiagNormalForm gU fU ∨ IsZZNormalForm gU fU ∨ IsA2NormalForm gU fU ∨ IsA3NormalForm gU fU) →
    (IsDiagNormalForm g f ∨ IsZZNormalForm g f ∨ IsA2NormalForm g f ∨ IsA3NormalForm g f) := by
  intro W U hUinv gU fU hU
  have hu₀W : u₀ ∈ W := Submodule.mem_span_singleton_self u₀
  have hu₀_orth : ∀ u ∈ U, g u₀ u = 0 := fun u hu => hgSymm.eq u u₀ ▸ hu u₀ hu₀W
  have hcomp : IsCompl W U := g.isCompl_span_singleton_orthogonal (by rw [hu₀_norm]; norm_num)
  have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0] at hu₀_norm; simp at hu₀_norm
  have hdimV : Module.finrank ℝ U + 1 = Module.finrank ℝ V := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcomp.symm
    rwa [finrank_span_singleton hu₀_ne] at hadd
  have hw2_eq : ∀ e' eb' : U,
      (fun j : Fin 2 => ((![e', eb'] j : U) : V)) = ![(e' : V), (eb' : V)] := fun e' eb' => by
    ext j; fin_cases j <;> rfl
  rcases hU with hDiag | hZZ | hA2 | hA3
  · left
    obtain ⟨B', α', hfB', hgB'⟩ := hDiag; let m := Module.finrank ℝ U
    let B₀ := Basis.mkFinCons u₀ B'
      (fun c y hy hcy => (smul_eq_zero.mp (Submodule.disjoint_def.mp hcomp.disjoint _
        (Submodule.smul_mem _ _ hu₀W)
        (by rw [eq_neg_of_add_eq_zero_left hcy]; exact Submodule.neg_mem _ hy))).resolve_right
          hu₀_ne)
      (fun z => by
        obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp
          (hcomp.sup_eq_top ▸ (Submodule.mem_top : z ∈ (⊤ : Submodule ℝ V)))
        obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hw
        exact ⟨-k, by simpa [add_comm, add_left_comm, add_assoc] using hy⟩)
    let eFin := finCongr hdimV
    refine ⟨B₀.reindex eFin, Fin.cons μ α' ∘ eFin.symm, fun i => ?_, fun i j => ?_⟩
    · obtain ⟨a, rfl⟩ := eFin.surjective i
      simp only [Basis.reindex_apply, Function.comp_apply, Equiv.symm_apply_apply]
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
      · simpa [B₀] using hfu₀
      · simpa [B₀, fU] using congrArg Subtype.val (hfB' j)
    · obtain ⟨a, rfl⟩ := eFin.surjective i; obtain ⟨b, rfl⟩ := eFin.surjective j
      simp only [Basis.reindex_apply, Equiv.symm_apply_apply, eFin.injective.eq_iff]
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j', rfl⟩
      · have hne : (eFin 0).val + 1 ≠ Module.finrank ℝ V := by
          have h0v : (eFin 0).val = 0 := rfl
          have hU' : 0 < Module.finrank ℝ U := hU_pos
          rw [h0v]; omega
        simp [B₀, hu₀_norm, hne]
      · simp [B₀, hu₀_orth (B' j') (B' j').2, (Fin.succ_ne_zero j').symm]
      · simp [B₀, hgSymm.eq (B' i') u₀, hu₀_orth (B' i') (B' i').2, Fin.succ_ne_zero i']
      · have hval : ((eFin i'.succ).val + 1 = Module.finrank ℝ V) ↔ (i'.val + 1 = m) := by
          have hiv : (eFin i'.succ).val = i'.val + 1 := rfl; rw [hiv, ← hdimV]; omega
        simpa [B₀, Fin.succ_inj, hval, gU] using hgB' i' j'
  · right; left
    rcases hZZ with ⟨hm, u', e', eb', α', a, b, hb, hli, hsp, huu, hue, hee, heb, heeb,
      hfu, hfe, hfeb⟩
    obtain ⟨u, α, hli', hsp', huu', huw', hfu'⟩ := prepend_block_family g hgSymm f hu₀_norm hfu₀
      hcomp hm hdimV u' α' ![e', eb'] hli hsp huu
      (fun i j => by fin_cases j; exacts [(hue i).1, (hue i).2])
      (fun i => congrArg Subtype.val (hfu i))
    rw [hw2_eq] at hli' hsp'
    exact ⟨by omega, u, e', eb', α, a, b, hb, hli', hsp', huu',
      fun i => ⟨huw' i 0, huw' i 1⟩, hee, heb, heeb, hfu',
      congrArg Subtype.val hfe, congrArg Subtype.val hfeb⟩
  · right; right; left
    rcases hA2 with ⟨hm, u', e', eb', α', a, ε, hε, hli, hsp, huu, hue, hee, heb, heeb,
      hfu, hfe, hfeb⟩
    obtain ⟨u, α, hli', hsp', huu', huw', hfu'⟩ := prepend_block_family g hgSymm f hu₀_norm hfu₀
      hcomp hm hdimV u' α' ![e', eb'] hli hsp huu
      (fun i j => by fin_cases j; exacts [(hue i).1, (hue i).2])
      (fun i => congrArg Subtype.val (hfu i))
    rw [hw2_eq] at hli' hsp'
    exact ⟨by omega, u, e', eb', α, a, ε, hε, hli', hsp', huu',
      fun i => ⟨huw' i 0, huw' i 1⟩, hee, heb, heeb, hfu',
      congrArg Subtype.val hfe, congrArg Subtype.val hfeb⟩
  · right; right; right
    rcases hA3 with ⟨hm, u', e', f₀', eb', α', a, hli, hsp, huu, hue, hee, heb, hef₀, hebf₀,
      heeb, hf₀f₀, hfu, hfe, hff₀, hfeb⟩
    obtain ⟨u, α, hli', hsp', huu', huw', hfu'⟩ := prepend_block_family g hgSymm f hu₀_norm hfu₀
      hcomp hm hdimV u' α' ![e', f₀', eb'] hli hsp huu
      (fun i j => by fin_cases j; exacts [(hue i).1, (hue i).2.1, (hue i).2.2])
      (fun i => congrArg Subtype.val (hfu i))
    have hw_eq : (fun j : Fin 3 => ((![e', f₀', eb'] j : U) : V)) =
        ![(e' : V), (f₀' : V), (eb' : V)] := by ext j; fin_cases j <;> rfl
    rw [hw_eq] at hli' hsp'
    exact ⟨by omega, u, e', f₀', eb', α, a, hli', hsp', huu',
      fun i => ⟨huw' i 0, huw' i 1, huw' i 2⟩, hee, heb, hef₀, hebf₀, heeb, hf₀f₀,
      hfu', congrArg Subtype.val hfe, congrArg Subtype.val hff₀, congrArg Subtype.val hfeb⟩

omit [FiniteDimensional ℝ V] in
private lemma bilin_pow_left (g : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V)
    (hT : ∀ u v, g (T u) v = g u (T v)) :
    ∀ (k : ℕ) (u v : V), g ((T ^ k) u) v = g u ((T ^ k) v)
  | 0, u, v => rfl
  | k + 1, u, v => by
    calc g ((T ^ (k + 1)) u) v
        = g ((T ^ k) (T u)) v := by rw [pow_succ, mul_apply_eq_comp]
      _ = g (T u) ((T ^ k) v) := bilin_pow_left g T hT k (T u) v
      _ = g u (T ((T ^ k) v)) := hT u ((T ^ k) v)
      _ = g u ((T ^ (k + 1)) v) := by rw [← mul_apply_eq_comp, ← pow_succ']

private lemma exists_lorentzianNormalForm_aux :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = n →
      ∀ (g : LinearMap.BilinForm ℝ V), g.IsSymm → g.Nondegenerate →
      _root_.sigNeg g.toQuadraticMap = 1 →
      ∀ (f : V →ₗ[ℝ] V), (∀ u v, g (f u) v = g u (f v)) →
      IsDiagNormalForm g f ∨ IsZZNormalForm g f ∨ IsA2NormalForm g f ∨ IsA3NormalForm g f := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hn g hgSymm hgNd hgSig f hf
    have hn_pos : 0 < Module.finrank ℝ V := by
      by_contra! h0
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp (Nat.le_zero.mp h0)
      have hsig0 : _root_.sigNeg g.toQuadraticMap = 0 := by
        rw [← QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero]
        intro x; rw [Subsingleton.elim x 0, map_zero]
      omega
    by_cases hnonnull : ∃ (μ : ℝ) (v : V), v ≠ 0 ∧ f v = μ • v ∧ g v v ≠ 0
    · obtain ⟨μ, v, hv0, hfv, hvv⟩ := hnonnull
      rcases hvv.lt_or_gt with hneg | hpos
      · left
        let r := (Real.sqrt (-g v v))⁻¹
        have hr_pos : 0 < -g v v := neg_pos.mpr hneg
        have hr_sq : r ^ 2 * (-g v v) = 1 := by
          rw [inv_pow, Real.sq_sqrt hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
        let w := r • v
        have hww : g w w = -1 := by
          simp only [w, map_smul, LinearMap.smul_apply, smul_eq_mul]; linear_combination -hr_sq
        have hfw : f w = μ • w := by simp only [w, map_smul, hfv, smul_comm r μ v]
        let W := Submodule.span ℝ {w}; have hwW : w ∈ W := Submodule.mem_span_singleton_self w
        have hWinv : ∀ x ∈ W, f x ∈ W := fun x hx => by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          rw [map_smul, hfw, smul_smul]; exact Submodule.smul_mem _ _ hwW
        have hcompW : IsCompl W (g.orthogonal W) :=
          g.isCompl_span_singleton_orthogonal (by rw [hww]; norm_num)
        obtain ⟨hcomp, hUinv, hUPos⟩ := posDef_orthogonal_of_sigNeg_eq_one g hgSymm hgNd hgSig f hf
          hWinv ((g.restrict_nondegenerate_iff_isCompl_orthogonal hgSymm.isRefl).mpr hcompW)
          (sigNeg_restrict_eq_one_of_neg g hgSig hwW (by rw [hww]; norm_num))
        obtain ⟨u, α, huU, huli, husp, huu, hfu⟩ :=
          exists_orthonormal_eigenvectors_of_posDef g hgSymm f hf hUinv hUPos
        let U := g.orthogonal W
        have hw_ne : w ≠ 0 := by intro h0; rw [h0] at hww; simp at hww
        have hdimV : Module.finrank ℝ U + 1 = Module.finrank ℝ V := by
          have hadd := Submodule.finrank_add_eq_of_isCompl hcomp.symm
          rwa [finrank_span_singleton hw_ne] at hadd
        have hli : LinearIndependent ℝ (Fin.cons w u) := by
          refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
          rw [Fin.sum_univ_succ] at hc; simp only [Fin.cons_zero, Fin.cons_succ] at hc
          have hUmem : ∑ i, c i.succ • u i ∈ U :=
            Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (huU i)
          have hcw_mem : c 0 • w ∈ U := by
            rw [eq_neg_of_add_eq_zero_left hc]; exact Submodule.neg_mem U hUmem
          have hc0 : c 0 = 0 := (smul_eq_zero.mp (Submodule.disjoint_def.mp hcomp.disjoint
            (c 0 • w) (Submodule.smul_mem W (c 0) hwW) hcw_mem)).resolve_right hw_ne
          have hc' := Fintype.linearIndependent_iff.mp huli (fun i => c i.succ)
            (by simpa [hc0] using hc)
          exact Fin.cases hc0 hc'
        have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (Fin.cons w u)) := by
          intro z _
          obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp
            (hcomp.sup_eq_top ▸ (Submodule.mem_top : z ∈ (⊤ : Submodule ℝ V)))
          obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hx
          obtain ⟨cy, hcy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (husp.symm ▸ hy)
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) ?_
          rw [← hcy]; exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        let B₀ := Basis.mk hli hsp; let m := Module.finrank ℝ U
        let swapLast : Fin (m + 1) ≃ Fin (m + 1) :=
          { toFun := Fin.cases (Fin.last m) Fin.castSucc, invFun := Fin.lastCases 0 Fin.succ
            left_inv := fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp
            right_inv := fun i => by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
        let eFin := swapLast.trans (finCongr hdimV)
        refine ⟨B₀.reindex eFin, Fin.cons μ α ∘ eFin.symm, fun i => ?_, fun i j => ?_⟩
        · obtain ⟨a, rfl⟩ := eFin.surjective i
          simp only [Basis.reindex_apply, Function.comp_apply, Equiv.symm_apply_apply, B₀,
            Basis.mk_apply]
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
          · exact hfw
          · exact hfu j
        · obtain ⟨a, rfl⟩ := eFin.surjective i; obtain ⟨b, rfl⟩ := eFin.surjective j
          simp only [Basis.reindex_apply, Equiv.symm_apply_apply, eFin.injective.eq_iff, B₀,
            Basis.mk_apply]
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j', rfl⟩
          · have hlast : (eFin 0).val + 1 = Module.finrank ℝ V := by
              simp [eFin, swapLast, m, hdimV]
            simp [hww, hlast]
          · simp only [Fin.cons_zero, Fin.cons_succ]
            rw [ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero j').symm]
            exact huU j' w hwW
          · simp only [Fin.cons_succ, Fin.cons_zero]
            rw [ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero i')]
            exact hgSymm.eq (u i') w ▸ huU i' w hwW
          · have hi' : (eFin i'.succ).val + 1 ≠ Module.finrank ℝ V := by
              simp [eFin, swapLast, m, ← hdimV]; omega
            simp [huu i' j', Fin.succ_inj, hi']
      · let r := (Real.sqrt (g v v))⁻¹
        have hr_sq : r ^ 2 * g v v = 1 := by
          rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
        let u₀ := r • v
        have hu₀_norm : g u₀ u₀ = 1 := by
          simp only [u₀, map_smul, LinearMap.smul_apply, smul_eq_mul]; linear_combination hr_sq
        have hfu₀ : f u₀ = μ • u₀ := by simp only [u₀, map_smul, hfv, smul_comm r μ v]
        let W := Submodule.span ℝ {u₀}; let U := g.orthogonal W
        have hu₀W : u₀ ∈ W := Submodule.mem_span_singleton_self u₀
        have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0] at hu₀_norm; simp at hu₀_norm
        have hcomp : IsCompl W U :=
          g.isCompl_span_singleton_orthogonal (by rw [hu₀_norm]; norm_num)
        have hWpos : (g.toQuadraticMap.restrict W).PosDef := by
          rintro ⟨x, hx⟩ hx0; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
          have hc0 : c ≠ 0 := by rintro rfl; apply hx0; ext; simp [← hc]
          change 0 < g x x; rw [← hc]
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hu₀_norm, mul_one]
          exact mul_self_pos.mpr hc0
        have hWSig : _root_.sigNeg (g.toQuadraticMap.restrict W) = 0 :=
          (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hWpos |>.1
        have hUSig : _root_.sigNeg (g.toQuadraticMap.restrict U) = 1 := by
          have hsum := sigNeg_orthogonal_of_isCompl g hgSymm hcomp
          rw [hgSig, hWSig, zero_add] at hsum; exact hsum.symm
        have hU_pos : 0 < Module.finrank ℝ U := by
          by_contra! h0
          have hsub : Subsingleton U := Module.finrank_zero_iff.mp (Nat.le_zero.mp h0)
          have hsig0 : _root_.sigNeg (g.toQuadraticMap.restrict U) = 0 := by
            rw [← QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero]
            intro x; rw [Subsingleton.elim x 0, map_zero]
          omega
        have hUinv : ∀ u ∈ U, f u ∈ U := fun u hu w hw => by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [hgSymm.eq u₀ (f u), hf u u₀, hfu₀, map_smul, smul_eq_mul, hgSymm.eq u u₀,
            hu u₀ hu₀W, mul_zero, mul_zero]
        have hdimV : Module.finrank ℝ U + 1 = Module.finrank ℝ V := by
          have hadd := Submodule.finrank_add_eq_of_isCompl hcomp.symm
          rwa [finrank_span_singleton hu₀_ne] at hadd
        have hU_lt : Module.finrank ℝ U < n := Nat.lt_of_succ_le (by rw [← hn, ← hdimV])
        exact prepend_spacelike_eigenvector g hgSymm f hf hu₀_norm hfu₀ hU_pos
          (ih (Module.finrank ℝ U) hU_lt U rfl (g.restrict U) ⟨fun x y => hgSymm.eq x.1 y.1⟩
            (g.nondegenerate_restrict_orthogonal_of_isCompl hgSymm.isRefl hgNd hcomp)
            hUSig (f.restrict hUinv) (fun x y => hf x.1 y.1))
    · push Not at hnonnull
      rcases exists_eigenvector_or_complex_plane hn_pos f with
        ⟨lam, v₀, hv₀, hfv₀⟩ | ⟨a, b, x, y, hb, hx0, hfx, hfy⟩
      · let T := f - lam • LinearMap.id
        have hTSymm : ∀ u v, g (T u) v = g u (T v) := fun u v => by
          simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hf u v]
        have hker_le : Module.finrank ℝ (LinearMap.ker T) ≤ 1 :=
          finrank_le_one_of_totally_isotropic g hgSymm hgNd hgSig fun w hw => by
            by_cases hw0 : w = 0
            · simp [hw0]
            · exact hnonnull lam w hw0 (sub_eq_zero.mp (LinearMap.mem_ker.mp hw))
        have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) :=
          finrank_pos_iff_exists_ne_zero.mpr
            ⟨⟨v₀, LinearMap.mem_ker.mpr (sub_eq_zero.mpr hfv₀)⟩, by simpa using hv₀⟩
        have hker1 : Module.finrank ℝ (LinearMap.ker T) = 1 := by omega
        have hT_real : ∀ μ : ℝ, Module.End.HasEigenvalue T μ → μ = 0 := by
          intro μ hμ; by_contra hμ0
          obtain ⟨v, hv1, hv_ne⟩ := hμ.exists_hasEigenvector
          have hTv : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv1
          have hfv : f v = (lam + μ) • v := by
            have hsub : f v - lam • v = μ • v := hTv
            rw [add_smul]; exact eq_add_of_sub_eq' hsub
          have hTv₀ : T v₀ = 0 := sub_eq_zero.mpr hfv₀
          have hv₀v : g v₀ v = 0 := by
            have h1 : g (T v₀) v = g v₀ (T v) := hTSymm v₀ v
            rw [hTv₀, map_zero, LinearMap.zero_apply, hTv, map_smul, smul_eq_mul] at h1
            exact (mul_eq_zero.mp h1.symm).resolve_left hμ0
          have hli : LinearIndependent ℝ ![v₀, v] := by
            refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
            have h0v : ![v₀, v] 0 = v₀ := rfl; have h1v : ![v₀, v] 1 = v := rfl
            rw [Fin.sum_univ_two, h0v, h1v] at hc
            have hcT := congrArg T hc
            simp only [map_add, map_smul, hTv₀, hTv, smul_zero, zero_add, map_zero,
              smul_smul] at hcT
            have hc1 : c 1 = 0 := by
              rcases smul_eq_zero.mp hcT with h0 | h0
              · exact (mul_eq_zero.mp h0).resolve_right hμ0
              · exact (hv_ne h0).elim
            have hc0 : c 0 = 0 := by
              simp only [hc1, zero_smul, add_zero] at hc
              exact (smul_eq_zero.mp hc).resolve_right hv₀
            intro i; fin_cases i <;> assumption
          exact not_linearIndependent_of_ortho_null g hgSymm hgNd hgSig
            (hnonnull lam v₀ hv₀ hfv₀) (hnonnull (lam + μ) v hv_ne hfv) hv₀v hli
        have hT_complex : ¬ ∃ (a b : ℝ) (x y : V),
            b ≠ 0 ∧ x ≠ 0 ∧ T x = a • x - b • y ∧ T y = b • x + a • y := by
          rintro ⟨a, b, x, y, hb, hx0, hTx, hTy⟩
          have hfx : f x = (lam + a) • x - b • y := by
            calc f x = T x + lam • x := (sub_add_cancel _ _).symm
              _ = (lam + a) • x - b • y := by rw [hTx]; module
          have hfy : f y = b • x + (lam + a) • y := by
            calc f y = T y + lam • y := (sub_add_cancel _ _).symm
              _ = b • x + (lam + a) • y := by rw [hTy]; module
          obtain ⟨e, eb, b', _, hW_sub, hee, heb, heeb, hfe, hfeb⟩ :=
            exists_hyperbolicPlane_of_complex_plane g hgSymm hgNd hgSig f hf hb hx0 hfx hfy
          obtain ⟨_, hWNd, hWSig⟩ := witt_plane_props g hgSymm hgSig hee heb heeb
          have h1 : e ∈ Submodule.span ℝ (Set.range ![e, eb]) := Submodule.subset_span ⟨0, rfl⟩
          have h2 : eb ∈ Submodule.span ℝ (Set.range ![e, eb]) := Submodule.subset_span ⟨1, rfl⟩
          have hWinv := witt2_span_invariant f e eb
            (by rw [hfe]
                exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))
            (by rw [hfeb]
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))
          obtain ⟨_, _, hUPos⟩ :=
            posDef_orthogonal_of_sigNeg_eq_one g hgSymm hgNd hgSig f hf hWinv hWNd hWSig
          have hTv₀ : T v₀ = 0 := sub_eq_zero.mpr hfv₀
          have hx_eq : 0 = a * g v₀ x - b * g v₀ y := by
            have h := hTSymm v₀ x
            rwa [hTv₀, map_zero, LinearMap.zero_apply, hTx, map_sub, map_smul, map_smul,
              smul_eq_mul, smul_eq_mul] at h
          have hy_eq : 0 = b * g v₀ x + a * g v₀ y := by
            have h := hTSymm v₀ y
            rwa [hTv₀, map_zero, LinearMap.zero_apply, hTy, map_add, map_smul, map_smul,
              smul_eq_mul, smul_eq_mul] at h
          have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
          have hv₀x : g v₀ x = 0 :=
            (mul_eq_zero.mp (by linear_combination -a * hx_eq - b * hy_eq)).resolve_left hpos.ne'
          have hv₀y : g v₀ y = 0 :=
            (mul_eq_zero.mp (by linear_combination b * hx_eq - a * hy_eq)).resolve_left hpos.ne'
          have hv₀U : v₀ ∈ g.orthogonal (Submodule.span ℝ (Set.range ![e, eb])) := by
            intro w hw; rw [range_fin2] at hw
            obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp (hW_sub hw)
            rw [hgSymm.eq (c • x + d • y) v₀]; simp [hv₀x, hv₀y]
          have hpos_v₀ : 0 < g v₀ v₀ := hUPos ⟨v₀, hv₀U⟩ (by simpa using hv₀)
          have hnull_v₀ : g v₀ v₀ = 0 := hnonnull lam v₀ hv₀ hfv₀
          linarith
        obtain ⟨m_ex, hm_ex_pos, hm_ex_zero⟩ :=
          exists_pow_eq_zero_of_no_nonzero_eigenvalue hn_pos T hT_real hT_complex
        classical
        let P : ℕ → Prop := fun k => 0 < k ∧ T ^ k = 0
        have hex : ∃ k, P k := ⟨m_ex, hm_ex_pos, hm_ex_zero⟩
        let m := Nat.find hex
        have hm_spec : P m := Nat.find_spec hex
        have hm_pos : 0 < m := hm_spec.1; have hm_zero : T ^ m = 0 := hm_spec.2
        have hT_pow_ne : ∀ k < m, 0 < k → T ^ k ≠ 0 := fun k hk hk0 h0 =>
          Nat.find_min hex hk ⟨hk0, h0⟩
        have hm_ne_one : m ≠ 1 := by
          intro hm1; rw [hm1] at hm_zero
          have hker_top : LinearMap.ker T = ⊤ :=
            LinearMap.ker_eq_top.mpr (by simpa using hm_zero)
          have hdim1 : Module.finrank ℝ V = 1 := by
            rw [← finrank_top ℝ V, ← hker_top]; exact hker1
          have hsp_top : Submodule.span ℝ {v₀} = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀, hdim1])
          have hg0 : g = 0 := by
            ext u w
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hsp_top.symm ▸ Submodule.mem_top :
              u ∈ Submodule.span ℝ {v₀})
            obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp (hsp_top.symm ▸ Submodule.mem_top :
              w ∈ Submodule.span ℝ {v₀})
            simp [hnonnull lam v₀ hv₀ hfv₀]
          have hsig0 : _root_.sigNeg g.toQuadraticMap = 0 := by
            rw [← QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero]; intro x; simp [hg0]
          omega
        have hm_lt_four : m < 4 := by
          by_contra! hm4
          obtain ⟨z, hz⟩ : ∃ z : V, (T ^ (m - 1)) z ≠ 0 := by
            by_contra! h; exact hT_pow_ne (m - 1) (by omega) (by omega) (LinearMap.ext h)
          let w₁ := (T ^ (m - 1)) z; let w₂ := (T ^ (m - 2)) z
          have hTw₁ : T w₁ = 0 := by
            have h1 : T ((T ^ (m - 1)) z) = (T ^ m) z := by
              rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hm_pos]
            rw [h1, hm_zero, LinearMap.zero_apply]
          have hTw₂ : T w₂ = w₁ := by
            rw [← mul_apply_eq_comp, ← pow_succ', show m - 2 + 1 = m - 1 by omega]
          have hpow_orth : ∀ i j : ℕ, m ≤ i + j → g ((T ^ i) z) ((T ^ j) z) = 0 := by
            intro i j hij; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
            rw [bilin_pow_left g T hTSymm i z ((T ^ j) z), ← mul_apply_eq_comp, ← pow_add, hd,
              pow_add, mul_apply_eq_comp, hm_zero, LinearMap.zero_apply, map_zero]
          have hli : LinearIndependent ℝ ![w₁, w₂] := by
            refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
            have h0v : ![w₁, w₂] 0 = w₁ := rfl; have h1v : ![w₁, w₂] 1 = w₂ := rfl
            rw [Fin.sum_univ_two, h0v, h1v] at hc
            have hc1 : c 1 = 0 := by
              have h := congrArg T hc
              simp only [map_add, map_smul, hTw₁, hTw₂, smul_zero, zero_add, map_zero] at h
              exact (smul_eq_zero.mp h).resolve_right hz
            have hc0 : c 0 = 0 := by
              simp only [hc1, zero_smul, add_zero] at hc
              exact (smul_eq_zero.mp hc).resolve_right hz
            intro i; fin_cases i <;> assumption
          exact not_linearIndependent_of_ortho_null g hgSymm hgNd hgSig
            (hpow_orth (m - 1) (m - 1) (by omega)) (hpow_orth (m - 2) (m - 2) (by omega))
            (hpow_orth (m - 1) (m - 2) (by omega)) hli
        rcases (by omega : m = 2 ∨ m = 3) with hm2 | hm3
        · right; right; left
          exact exists_a2NormalForm_of_nilpotent_two g hgSymm hgNd hgSig f hf lam hker1
            (hm2 ▸ hm_zero) (hT_pow_ne 1 (by omega) one_pos)
        · right; right; right
          exact exists_a3NormalForm_of_nilpotent_three g hgSymm hgNd hgSig f hf lam
            (hm3 ▸ hm_zero) (hT_pow_ne 2 (by omega) two_pos)
      · right; left
        exact exists_zzNormalForm_of_complex_plane g hgSymm hgNd hgSig f hf hb hx0 hfx hfy

end ClassificationProofs

section MainTheorems

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **O'Neill's classification of self-adjoint operators on Lorentzian vector spaces**:
every `g`-self-adjoint endomorphism `f` of a finite-dimensional real Lorentzian vector space
`(V, g)` admits a basis putting `(f, g)` into one of the four normal forms:
`{diag}`, `{n-2, z\bar{z}}`, `{n, a2}`, or `{n, a3}` (generalizing the `dim V ≥ 3` hypothesis to
all finite dimensions). -/
theorem exists_lorentzianNormalForm
    (g : LinearMap.BilinForm ℝ V) (hgSymm : g.IsSymm) (hgNd : g.Nondegenerate)
    (hgSig : _root_.sigNeg g.toQuadraticMap = 1)
    (f : V →ₗ[ℝ] V) (hf : ∀ u v, g (f u) v = g u (f v)) :
    IsDiagNormalForm g f ∨ IsZZNormalForm g f ∨ IsA2NormalForm g f ∨ IsA3NormalForm g f :=
  exists_lorentzianNormalForm_aux (Module.finrank ℝ V) V rfl g hgSymm hgNd hgSig f hf

/-- Matrix-form version of O'Neill's classification: every `g`-self-adjoint endomorphism `f` on a
finite-dimensional real Lorentzian vector space `(V, g)` admits a basis `B` in which
`LinearMap.toMatrix B B f` and `LinearMap.toMatrix₂ B B g` take one of the four canonical
block-diagonal forms. -/
theorem exists_lorentzianNormalForm_matrix
    (g : LinearMap.BilinForm ℝ V) (hgSymm : g.IsSymm) (hgNd : g.Nondegenerate)
    (hgSig : _root_.sigNeg g.toQuadraticMap = 1)
    (f : V →ₗ[ℝ] V) (hf : ∀ u v, g (f u) v = g u (f v)) :
    (∃ (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
        (α : Fin (Module.finrank ℝ V) → ℝ),
        LinearMap.toMatrix B B f = Matrix.diagonal α ∧
        LinearMap.toMatrix₂ B B g = lorentzDiagMetricMatrix (Module.finrank ℝ V)) ∨
    (∃ (hn2 : 2 ≤ Module.finrank ℝ V) (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
        (α : Fin (Module.finrank ℝ V - 2) → ℝ) (a b : ℝ),
        b ≠ 0 ∧
        LinearMap.toMatrix B B f = zzOperatorMatrix hn2 α a b ∧
        LinearMap.toMatrix₂ B B g = lorentzNull2MetricMatrix hn2) ∨
    (∃ (hn2 : 2 ≤ Module.finrank ℝ V) (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
        (α : Fin (Module.finrank ℝ V - 2) → ℝ) (a ε : ℝ),
        (ε = 1 ∨ ε = -1) ∧
        LinearMap.toMatrix B B f = a2OperatorMatrix hn2 α a ε ∧
        LinearMap.toMatrix₂ B B g = lorentzNull2MetricMatrix hn2) ∨
    (∃ (hn3 : 3 ≤ Module.finrank ℝ V) (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
        (α : Fin (Module.finrank ℝ V - 3) → ℝ) (a : ℝ),
        LinearMap.toMatrix B B f = a3OperatorMatrix hn3 α a ∧
        LinearMap.toMatrix₂ B B g = lorentzNull3MetricMatrix hn3) := by
  rcases exists_lorentzianNormalForm g hgSymm hgNd hgSig f hf with h | h | h | h
  · exact Or.inl ((isDiagNormalForm_iff_exists_basis_toMatrix g f).mp h)
  · exact Or.inr (Or.inl ((isZZNormalForm_iff_exists_basis_toMatrix g hgSymm f).mp h))
  · exact Or.inr (Or.inr (Or.inl ((isA2NormalForm_iff_exists_basis_toMatrix g hgSymm f).mp h)))
  · exact Or.inr (Or.inr (Or.inr ((isA3NormalForm_iff_exists_basis_toMatrix g hgSymm f).mp h)))

end MainTheorems

end Papers.arxiv_2402_16381
