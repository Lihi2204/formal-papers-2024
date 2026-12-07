module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v3),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12286.AngleEquivalence

/-!
# Angle Operator Equivalence and CCR Relations (Lemma 4.5 & Theorem 4.9)

Formalization of **Lemma 4.5 (`\label{uag}`)**, the telescoping commutator lemma
`opComm_numberOp_opLog_of_shift`, the CCR identities `[N, S_0] = -i 1` on `𝒩_0`,
`[N, S_1] = -i 1` on `𝒩_1`, `[N, h_0] = -i 1` on `ℳ_0`, and `[N, h_1] = -i 1` on `ℳ_1`,
and **Theorem 4.9 (`\label{ang}`)** (`S_0 = L_{A0}` on `𝒩_0`, `S_1 = L_{A1}` on `𝒩_1`,
`U h_0 U* = L_{A0}`, `U h_1 U* = L_{A1}`) from Sections 4.1–4.2 of Fumio Hiroshima and
Noriaki Teranishi, *Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v3`).

## Main declarations

- `opH0`, `opH1`: `opArctanPaper opQInvP` and `opArctanPaper opPQInv` (matching the sign
  convention of Definition 4.4 so `U h_0 U* = S_0 = L_{A0}` and `U h_1 U* = S_1 = L_{A1}`).
- `wienerItoU_opArctan_qInvP_eq`, `wienerItoU_opArctan_pQInv_eq`, `wienerItoU_opH0_eq_opS0`,
  `wienerItoU_opH1_eq_opS1`: **Lemma 4.5 (`\label{uag}`)**.
- `opS0_eq_opLA0_on_N0`, `opS1_eq_opLA1_on_N1`,
  `wienerItoU_opH0_eq_opLA0`, `wienerItoU_opH1_eq_opLA1`: **Theorem 4.9 (`\label{ang}`)**.
- `numberOp_closed`, `opComm_numberOp_opLog_of_shift`: closedness of `N` and the general
  telescoping commutator identity `[N, log B] = -m` when `[N, B] = -m B`.
- `opComm_numberOp_opS0_on_N0`, `opComm_numberOp_opS1_on_N1`,
  `opComm_numberOpL2_opH0_on_M0`, `opComm_numberOpL2_opH1_on_M1`: CCR identities on
  `𝒩_0, 𝒩_1, ℳ_0, ℳ_1`.

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v3`):
Section 4.1 (lines 737–897) and Section 4.2 (lines 966–1011).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

/-! ### 1. Unitary Conjugation of `opArctan` and Domain-Restricted `opLog` -/

section UnitaryAndRestriction

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private lemma unitaryConj_pow_iff (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁) (k : ℕ) (φ : H₂) :
    (φ ∈ ((LinearPMap.unitaryConj U T).pow k).domain ↔ U.symm φ ∈ (T.pow k).domain) ∧
      ∀ (h1 : φ ∈ ((LinearPMap.unitaryConj U T).pow k).domain)
        (h2 : U.symm φ ∈ (T.pow k).domain),
        (LinearPMap.unitaryConj U T).pow k ⟨φ, h1⟩ = U (T.pow k ⟨U.symm φ, h2⟩) := by
  induction k generalizing φ with
  | zero =>
    refine ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero,
      LinearPMap.pow_domain, LinearPMap.domainPow_zero]; simp, fun h1 h2 ↦ ?_⟩
    exact (U.apply_symm_apply φ).symm
  | succ k ih =>
    have hiff : φ ∈ ((LinearPMap.unitaryConj U T).pow (k + 1)).domain ↔
        U.symm φ ∈ (T.pow (k + 1)).domain := by
      rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ, LinearPMap.pow_domain,
        LinearPMap.mem_domainPow_succ]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : U.symm φ ∈ T.domain := LinearPMap.mem_unitaryConj_domain_iff.mp h1
        refine ⟨h1', ?_⟩
        have hstep := (ih ((LinearPMap.unitaryConj U T) ⟨φ, h1⟩)).1.mp h2
        have heq : U.symm ((LinearPMap.unitaryConj U T) ⟨φ, h1⟩) = T ⟨U.symm φ, h1'⟩ := by
          rw [LinearPMap.unitaryConj_apply]; simp
        rwa [heq] at hstep
      · rintro ⟨h1, h2⟩
        have h1' : φ ∈ (LinearPMap.unitaryConj U T).domain :=
          LinearPMap.mem_unitaryConj_domain_iff.mpr h1
        refine ⟨h1', ?_⟩
        have heq : U.symm ((LinearPMap.unitaryConj U T) ⟨φ, h1'⟩) = T ⟨U.symm φ, h1⟩ := by
          rw [LinearPMap.unitaryConj_apply]; simp
        exact (ih ((LinearPMap.unitaryConj U T) ⟨φ, h1'⟩)).1.mpr (by rwa [heq])
    refine ⟨hiff, fun h1 h2 ↦ ?_⟩
    rw [LinearPMap.pow_succ_apply, LinearPMap.pow_succ_apply]
    have h1d : φ ∈ (LinearPMap.unitaryConj U T).domain :=
      LinearPMap.domainPow_succ_le_domain _ k h1
    have h2d : U.symm φ ∈ T.domain := LinearPMap.domainPow_succ_le_domain _ k h2
    have hnext2 : T ⟨U.symm φ, h2d⟩ ∈ (T.pow k).domain := LinearPMap.apply_mem_domainPow h2
    have hval : U.symm ((LinearPMap.unitaryConj U T) ⟨φ, h1d⟩) = T ⟨U.symm φ, h2d⟩ := by
      rw [LinearPMap.unitaryConj_apply]; simp
    have hrec := (ih ((LinearPMap.unitaryConj U T) ⟨φ, h1d⟩)).2
      (LinearPMap.apply_mem_domainPow h1) (by rwa [hval])
    rw [hrec]
    congr 2; exact Subtype.ext hval

theorem unitaryConj_opArctan_iff (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →ₗ.[ℂ] H₁) (φ : H₂) :
    (φ ∈ (opArctan (LinearPMap.unitaryConj U T)).domain ↔ U.symm φ ∈ (opArctan T).domain) ∧
      ∀ (h1 : φ ∈ (opArctan (LinearPMap.unitaryConj U T)).domain)
        (h2 : U.symm φ ∈ (opArctan T).domain),
        opArctan (LinearPMap.unitaryConj U T) ⟨φ, h1⟩ = U (opArctan T ⟨U.symm φ, h2⟩) := by
  have hiff : φ ∈ (opArctan (LinearPMap.unitaryConj U T)).domain ↔
      U.symm φ ∈ (opArctan T).domain := by
    change (∃ hdom : ∀ k : ℕ, φ ∈ ((LinearPMap.unitaryConj U T).pow (2 * k + 1)).domain,
        ∃ L : H₂, Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
          (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ)) •
            (LinearPMap.unitaryConj U T).pow (2 * k + 1)) ⟨φ, hdom k⟩) atTop (𝓝 L)) ↔
      ∃ hdom : ∀ k : ℕ, U.symm φ ∈ (T.pow (2 * k + 1)).domain,
        ∃ L : H₁, Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
          (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ)) • T.pow (2 * k + 1))
            ⟨U.symm φ, hdom k⟩) atTop (𝓝 L)
    constructor
    · rintro ⟨hdom, L, hL⟩
      have hdom' : ∀ k : ℕ, U.symm φ ∈ (T.pow (2 * k + 1)).domain :=
        fun k ↦ (unitaryConj_pow_iff U T (2 * k + 1) φ).1.mp (hdom k)
      refine ⟨hdom', U.symm L, ?_⟩
      have hcomp := (U.symm.continuous.tendsto L).comp hL
      refine hcomp.congr fun K ↦ ?_
      simp only [Function.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change U.symm (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ)) •
          (LinearPMap.unitaryConj U T).pow (2 * k + 1) ⟨φ, hdom k⟩) = _
      rw [(unitaryConj_pow_iff U T (2 * k + 1) φ).2 (hdom k) (hdom' k), map_smul,
        U.symm_apply_apply]
      rfl
    · rintro ⟨hdom, L, hL⟩
      have hdom' : ∀ k : ℕ, φ ∈ ((LinearPMap.unitaryConj U T).pow (2 * k + 1)).domain :=
        fun k ↦ (unitaryConj_pow_iff U T (2 * k + 1) φ).1.mpr (hdom k)
      refine ⟨hdom', U L, ?_⟩
      have hcomp := (U.continuous.tendsto L).comp hL
      refine hcomp.congr fun K ↦ ?_
      simp only [Function.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change U (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ)) • T.pow (2 * k + 1) ⟨U.symm φ, hdom k⟩) = _
      rw [map_smul, ← (unitaryConj_pow_iff U T (2 * k + 1) φ).2 (hdom' k) (hdom k)]
      rfl
  refine ⟨hiff, fun h1 h2 ↦ ?_⟩
  obtain ⟨hdom2, L2, hL2⟩ := h2
  have hval2 : opArctan T ⟨U.symm φ, ⟨hdom2, L2, hL2⟩⟩ = L2 :=
    opSeries_apply_eq
      (T := fun k ↦ (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ))) • T.pow (2 * k + 1))
      hdom2 hL2
  have hdom1 : ∀ k : ℕ, φ ∈ ((LinearPMap.unitaryConj U T).pow (2 * k + 1)).domain :=
    fun k ↦ (unitaryConj_pow_iff U T (2 * k + 1) φ).1.mpr (hdom2 k)
  have hL1 : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
      (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ)) •
        (LinearPMap.unitaryConj U T).pow (2 * k + 1)) ⟨φ, hdom1 k⟩) atTop (𝓝 (U L2)) := by
    have hcomp := (U.continuous.tendsto L2).comp hL2
    refine hcomp.congr fun K ↦ ?_
    simp only [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change U (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ)) • T.pow (2 * k + 1) ⟨U.symm φ, hdom2 k⟩) = _
    rw [map_smul, ← (unitaryConj_pow_iff U T (2 * k + 1) φ).2 (hdom1 k) (hdom2 k)]
    rfl
  rw [hval2]
  exact opSeries_apply_eq
    (T := fun k ↦ (((-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ))) •
      (LinearPMap.unitaryConj U T).pow (2 * k + 1))
    hdom1 hL1

/-- If `V` is a `B`-invariant submodule inside `A.domain` on which `A = B`, then `opLog A` and
`opLog B` have the same domain membership and values on `V`. -/
private lemma opLog_eq_of_invariant_submodule {V : Submodule ℂ ell2} {A : ell2 →ₗ.[ℂ] ell2}
    {B : ell2 →L[ℂ] ell2} (hV_dom : V ≤ A.domain) (hV_inv : ∀ v ∈ V, B v ∈ V)
    (hAB : ∀ v (hv : v ∈ V), A ⟨v, hV_dom hv⟩ = B v) :
    ∀ v ∈ V, (v ∈ (opLog A).domain ↔ v ∈ (opLog (B.toLinearMap.toPMap ⊤)).domain) ∧
      ∀ (h1 : v ∈ (opLog A).domain) (h2 : v ∈ (opLog (B.toLinearMap.toPMap ⊤)).domain),
        opLog A ⟨v, h1⟩ = opLog (B.toLinearMap.toPMap ⊤) ⟨v, h2⟩ := by
  let Bpmap : ell2 →ₗ.[ℂ] ell2 := B.toLinearMap.toPMap ⊤
  have hpow : ∀ (k : ℕ) (v : ell2) (hv : v ∈ V),
      ∃ (h1 : v ∈ ((oneSubOp A).pow k).domain) (h2 : v ∈ ((oneSubOp Bpmap).pow k).domain),
        (oneSubOp A).pow k ⟨v, h1⟩ = (oneSubOp Bpmap).pow k ⟨v, h2⟩ ∧
          (oneSubOp A).pow k ⟨v, h1⟩ ∈ V := by
    intro k
    induction k with
    | zero =>
      intro v hv
      refine ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top,
        by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top,
        rfl, hv⟩
    | succ k ih =>
      intro v hv
      have h1v : v ∈ (oneSubOp A).domain := by rw [oneSubOp_domain]; exact hV_dom hv
      have h2v : v ∈ (oneSubOp Bpmap).domain := by rw [oneSubOp_domain]; exact Submodule.mem_top
      have hstep_eq : oneSubOp A ⟨v, h1v⟩ = v - B v := by
        change v - A ⟨v, hV_dom hv⟩ = v - B v
        rw [hAB v hv]
      have hstep_B : oneSubOp Bpmap ⟨v, h2v⟩ = v - B v := rfl
      have hstep_mem : v - B v ∈ V := V.sub_mem hv (hV_inv v hv)
      obtain ⟨hk1, hk2, hkeq, hkV⟩ := ih (v - B v) hstep_mem
      have hdom1 : v ∈ ((oneSubOp A).pow (k + 1)).domain := by
        rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
        exact ⟨h1v, by rwa [hstep_eq]⟩
      have hdom2 : v ∈ ((oneSubOp Bpmap).pow (k + 1)).domain := by
        rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
        exact ⟨h2v, by rwa [hstep_B]⟩
      refine ⟨hdom1, hdom2, ?_, ?_⟩
      · rw [LinearPMap.pow_succ_apply, LinearPMap.pow_succ_apply]
        have hs1 : (⟨oneSubOp A ⟨v, h1v⟩, LinearPMap.apply_mem_domainPow hdom1⟩ :
            ((oneSubOp A).pow k).domain) = ⟨v - B v, hk1⟩ := Subtype.ext hstep_eq
        have hs2 : (⟨oneSubOp Bpmap ⟨v, h2v⟩, LinearPMap.apply_mem_domainPow hdom2⟩ :
            ((oneSubOp Bpmap).pow k).domain) = ⟨v - B v, hk2⟩ := Subtype.ext hstep_B
        rw [hs1, hs2, hkeq]
      · rw [LinearPMap.pow_succ_apply]
        have hs1 : (⟨oneSubOp A ⟨v, h1v⟩, LinearPMap.apply_mem_domainPow hdom1⟩ :
            ((oneSubOp A).pow k).domain) = ⟨v - B v, hk1⟩ := Subtype.ext hstep_eq
        rw [hs1]; exact hkV
  intro v hv
  have hdomA : ∀ k : ℕ, v ∈ ((oneSubOp A).pow (k + 1)).domain := fun k ↦ (hpow (k + 1) v hv).1
  have hdomB : ∀ k : ℕ, v ∈ ((oneSubOp Bpmap).pow (k + 1)).domain :=
    fun k ↦ (hpow (k + 1) v hv).2.1
  have hsum_eq : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (k + 1))
        ⟨v, hdomA k⟩) =
      (∑ k ∈ Finset.range K, ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1))
        ⟨v, hdomB k⟩) := fun K ↦ Finset.sum_congr rfl fun k _ ↦ by
    change (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (k + 1) ⟨v, hdomA k⟩ =
      (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1) ⟨v, hdomB k⟩
    rw [(hpow (k + 1) v hv).2.2.1]
  have hiff : v ∈ (opLog A).domain ↔ v ∈ (opLog Bpmap).domain := by
    constructor
    · rintro ⟨_, L, hL⟩
      refine ⟨hdomB, L, hL.congr fun K ↦ hsum_eq K⟩
    · rintro ⟨_, L, hL⟩
      refine ⟨hdomA, L, hL.congr fun K ↦ (hsum_eq K).symm⟩
  refine ⟨hiff, fun h1 h2 ↦ ?_⟩
  obtain ⟨hdom2, L, hL⟩ := h2
  have hL1 : Tendsto (fun K ↦ ∑ k ∈ Finset.range K,
      ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (k + 1)) ⟨v, hdomA k⟩) atTop (𝓝 L) :=
    hL.congr fun K ↦ (hsum_eq K).symm
  have hvalA : opLog A ⟨v, h1⟩ = L :=
    opSeries_apply_eq
      (T := fun k ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp A).pow (k + 1))
      hdomA hL1
  have hvalB : opLog Bpmap ⟨v, ⟨hdom2, L, hL⟩⟩ = L :=
    opSeries_apply_eq
      (T := fun k ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1))
      hdom2 hL
  rw [hvalA, hvalB]

end UnitaryAndRestriction

/-! ### 2. Lemma 4.5 (`\label{uag}`) and Theorem 4.9 (`\label{ang}`) -/

section Lemma45AndTheorem48

/-- `h_0 = -arctan(q⁻¹ p) = opArctanPaper (q⁻¹ p)` on `L²(ℝ)` (Definition 4.4 / Theorem 4.7). -/
@[expose]
def opH0 : L2R →ₗ.[ℂ] L2R :=
  opArctanPaper opQInvP

/-- `h_1 = -arctan(p q⁻¹) = opArctanPaper (p q⁻¹)` on `L²(ℝ)` (Definition 4.4 / Theorem 4.7). -/
@[expose]
def opH1 : L2R →ₗ.[ℂ] L2R :=
  opArctanPaper opPQInv

private lemma even_basis_cayley_package (n : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    let v : ell2 := wienerItoU (gaussPolyLp (2 * n) h0)
    ∃ (hArc : gaussPolyLp (2 * n) h0 ∈ (opArctan opQInvP).domain)
      (hS0 : v ∈ opS0.domain) (hLA0 : v ∈ opLA0.domain),
      wienerItoU (opArctan opQInvP ⟨gaussPolyLp (2 * n) h0, hArc⟩) = -opS0 ⟨v, hS0⟩ ∧
      opS0 ⟨v, hS0⟩ = opLA0 ⟨v, hLA0⟩ ∧
      Tendsto (fun K : ℕ ↦ ((ContinuousLinearMap.id ℂ ell2 - shiftB0CLM) ^ K) v) atTop (𝓝 0) := by
  intro v
  let e : ℕ → ell2 := fun j ↦ wienerItoU (gaussPolyLp (2 * j) h0)
  have hA : ∀ j : ℕ, ∃ hj : e j ∈ (LinearPMap.unitaryConj wienerItoU opQInvP).domain,
      LinearPMap.unitaryConj wienerItoU opQInvP ⟨e j, hj⟩ =
        (Complex.I * (α : ℂ)) • e j + (-2 * Complex.I * (j : ℂ)) • e (j - 1) := fun j ↦ by
    have hj : e j ∈ (LinearPMap.unitaryConj wienerItoU opQInvP).domain := by
      rw [LinearPMap.mem_unitaryConj_domain_iff]
      simpa [e] using gaussPolyLp_even_mem_opQInvP_domain j h0
    refine ⟨hj, ?_⟩
    rw [LinearPMap.unitaryConj_apply]
    have hsub : (⟨wienerItoU.symm (e j),
        by simpa [e] using gaussPolyLp_even_mem_opQInvP_domain j h0⟩ : opQInvP.domain) =
        ⟨gaussPolyLp (2 * j) h0, gaussPolyLp_even_mem_opQInvP_domain j h0⟩ :=
      Subtype.ext (wienerItoU.symm_apply_apply _)
    rw [hsub, opQInvP_gaussPolyLp_even j h0, map_add, map_smul, map_smul]
  have hB : ∀ j : ℕ, ((1 + α : ℝ) : ℂ) • shiftB0CLM (e j) - (2 * (j : ℂ)) • shiftB0CLM (e (j - 1)) =
      ((1 - α : ℝ) : ℂ) • e j + (2 * (j : ℂ)) • e (j - 1) :=
    fun j ↦ shiftB0CLM_cayley_gaussPolyLp j h0
  obtain ⟨hArcU, hLogB, heqU, hC0, _⟩ := opArctan_eq_neg_I_div_two_opLog_of_cayley h0 h1 hA hB n
  let V : Submodule ℂ ell2 := Submodule.span ℂ {w : ell2 | ∃ j ≤ n, w = e j}
  have hV_dom : V ≤ opB0.domain := by
    refine Submodule.span_le.mpr ?_
    rintro w ⟨j, _, rfl⟩
    change e j ∈ opB0.domain
    rw [mem_opB0_domain_iff]
    exact ⟨wienerItoU_gaussPolyLp_mem_annihOp_domain (2 * j) h0,
      ((mem_l2Even_iff_wienerItoU _).mp (gaussPolyLp_even_mem_l2Even j h0)) 0⟩
  have hV_inv : ∀ w ∈ V, shiftB0CLM w ∈ V := by
    intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact V.add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact V.smul_mem c hx) hw
    rintro _ ⟨j, hj, rfl⟩
    have hj_mem := (opArctan_eq_neg_I_div_two_opLog_of_cayley h0 h1 hA hB j).2.2.2.2
    exact Submodule.span_mono (by rintro z ⟨i, hi, rfl⟩; exact ⟨i, le_trans hi hj, rfl⟩) hj_mem
  have hAB : ∀ w (hw : w ∈ V), opB0 ⟨w, hV_dom hw⟩ = shiftB0CLM w := fun w hw ↦ by
    ext k; exact opB0_apply (hV_dom hw) k
  have hvV : v ∈ V := Submodule.subset_span ⟨n, le_rfl, rfl⟩
  have hlog_eq := opLog_eq_of_invariant_submodule hV_dom hV_inv hAB v hvV
  have hLog0 : v ∈ (opLog opB0).domain := hlog_eq.1.mpr hLogB
  have hArc : gaussPolyLp (2 * n) h0 ∈ (opArctan opQInvP).domain := by
    have h := (unitaryConj_opArctan_iff wienerItoU opQInvP v).1.mp hArcU
    simpa [v] using h
  refine ⟨hArc, hLog0, hLogB, ?_, ?_, hC0⟩
  · have hu := (unitaryConj_opArctan_iff wienerItoU opQInvP v).2 hArcU (by simpa [v] using hArc)
    have hsub : (⟨wienerItoU.symm v, by simpa [v] using hArc⟩ : (opArctan opQInvP).domain) =
        ⟨gaussPolyLp (2 * n) h0, hArc⟩ := Subtype.ext (wienerItoU.symm_apply_apply _)
    rw [hsub] at hu
    rw [← hu, heqU, ← hlog_eq.2 hLog0 hLogB]
    change (-(Complex.I / 2)) • opLog opB0 ⟨v, hLog0⟩ = -((Complex.I / 2) • opLog opB0 ⟨v, hLog0⟩)
    rw [neg_smul]
  · change (Complex.I / 2) • opLog opB0 ⟨v, hLog0⟩ =
      (Complex.I / 2) • opLog (shiftB0CLM.toLinearMap.toPMap ⊤) ⟨v, hLogB⟩
    rw [hlog_eq.2 hLog0 hLogB]

private lemma odd_basis_cayley_package (n : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    let v : ell2 := wienerItoU (gaussPolyLp (2 * n + 1) h0)
    ∃ (hArc : gaussPolyLp (2 * n + 1) h0 ∈ (opArctan opPQInv).domain)
      (hS1 : v ∈ opS1.domain) (hLA1 : v ∈ opLA1.domain),
      wienerItoU (opArctan opPQInv ⟨gaussPolyLp (2 * n + 1) h0, hArc⟩) = -opS1 ⟨v, hS1⟩ ∧
      opS1 ⟨v, hS1⟩ = opLA1 ⟨v, hLA1⟩ ∧
      Tendsto (fun K : ℕ ↦ ((ContinuousLinearMap.id ℂ ell2 - shiftB1CLM) ^ K) v) atTop (𝓝 0) := by
  intro v
  let e : ℕ → ell2 := fun j ↦ wienerItoU (gaussPolyLp (2 * j + 1) h0)
  have hA : ∀ j : ℕ, ∃ hj : e j ∈ (LinearPMap.unitaryConj wienerItoU opPQInv).domain,
      LinearPMap.unitaryConj wienerItoU opPQInv ⟨e j, hj⟩ =
        (Complex.I * (α : ℂ)) • e j + (-2 * Complex.I * (j : ℂ)) • e (j - 1) := fun j ↦ by
    have hj : e j ∈ (LinearPMap.unitaryConj wienerItoU opPQInv).domain := by
      rw [LinearPMap.mem_unitaryConj_domain_iff]
      simpa [e] using gaussPolyLp_odd_mem_opPQInv_domain j h0
    refine ⟨hj, ?_⟩
    rw [LinearPMap.unitaryConj_apply]
    have hsub : (⟨wienerItoU.symm (e j),
        by simpa [e] using gaussPolyLp_odd_mem_opPQInv_domain j h0⟩ : opPQInv.domain) =
        ⟨gaussPolyLp (2 * j + 1) h0, gaussPolyLp_odd_mem_opPQInv_domain j h0⟩ :=
      Subtype.ext (wienerItoU.symm_apply_apply _)
    rw [hsub, opPQInv_gaussPolyLp_odd j h0, map_add, map_smul, map_smul]
  have hB : ∀ j : ℕ, ((1 + α : ℝ) : ℂ) • shiftB1CLM (e j) - (2 * (j : ℂ)) • shiftB1CLM (e (j - 1)) =
      ((1 - α : ℝ) : ℂ) • e j + (2 * (j : ℂ)) • e (j - 1) :=
    fun j ↦ shiftB1CLM_cayley_gaussPolyLp j h0
  obtain ⟨hArcU, hLogB, heqU, hC0, _⟩ := opArctan_eq_neg_I_div_two_opLog_of_cayley h0 h1 hA hB n
  let V : Submodule ℂ ell2 := Submodule.span ℂ {w : ell2 | ∃ j ≤ n, w = e j}
  have hV_dom : V ≤ opB1.domain := by
    refine Submodule.span_le.mpr ?_
    rintro w ⟨j, _, rfl⟩
    change e j ∈ opB1.domain
    rw [mem_opB1_domain_iff]
    exact ((mem_l2Odd_iff_wienerItoU _).mp (gaussPolyLp_odd_mem_l2Odd j h0)) 0
  have hV_inv : ∀ w ∈ V, shiftB1CLM w ∈ V := by
    intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact V.add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact V.smul_mem c hx) hw
    rintro _ ⟨j, hj, rfl⟩
    have hj_mem := (opArctan_eq_neg_I_div_two_opLog_of_cayley h0 h1 hA hB j).2.2.2.2
    exact Submodule.span_mono (by rintro z ⟨i, hi, rfl⟩; exact ⟨i, le_trans hi hj, rfl⟩) hj_mem
  have hAB : ∀ w (hw : w ∈ V), opB1 ⟨w, hV_dom hw⟩ = shiftB1CLM w := fun w hw ↦ by
    ext k; exact opB1_apply (hV_dom hw) k
  have hvV : v ∈ V := Submodule.subset_span ⟨n, le_rfl, rfl⟩
  have hlog_eq := opLog_eq_of_invariant_submodule hV_dom hV_inv hAB v hvV
  have hLog1 : v ∈ (opLog opB1).domain := hlog_eq.1.mpr hLogB
  have hArc : gaussPolyLp (2 * n + 1) h0 ∈ (opArctan opPQInv).domain := by
    have h := (unitaryConj_opArctan_iff wienerItoU opPQInv v).1.mp hArcU
    simpa [v] using h
  refine ⟨hArc, hLog1, hLogB, ?_, ?_, hC0⟩
  · have hu := (unitaryConj_opArctan_iff wienerItoU opPQInv v).2 hArcU (by simpa [v] using hArc)
    have hsub : (⟨wienerItoU.symm v, by simpa [v] using hArc⟩ : (opArctan opPQInv).domain) =
        ⟨gaussPolyLp (2 * n + 1) h0, hArc⟩ := Subtype.ext (wienerItoU.symm_apply_apply _)
    rw [hsub] at hu
    rw [← hu, heqU, ← hlog_eq.2 hLog1 hLogB]
    change (-(Complex.I / 2)) • opLog opB1 ⟨v, hLog1⟩ = -((Complex.I / 2) • opLog opB1 ⟨v, hLog1⟩)
    rw [neg_smul]
  · change (Complex.I / 2) • opLog opB1 ⟨v, hLog1⟩ =
      (Complex.I / 2) • opLog (shiftB1CLM.toLinearMap.toPMap ⊤) ⟨v, hLogB⟩
    rw [hlog_eq.2 hLog1 hLogB]

theorem subspaceM0_le_opArctan_qInvP_domain : subspaceM0 ≤ (opArctan opQInvP).domain := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨n, α, h0, h1, rfl⟩
  exact (even_basis_cayley_package n h0 h1).1

theorem subspaceM1_le_opArctan_pQInv_domain : subspaceM1 ≤ (opArctan opPQInv).domain := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨n, α, h0, h1, rfl⟩
  exact (odd_basis_cayley_package n h0 h1).1

theorem subspaceN0_le_opS0_domain : subspaceN0 ≤ opS0.domain := by
  rw [← map_subspaceM0_eq_subspaceN0]
  rintro _ ⟨f, hf, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact opS0.domain.add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact opS0.domain.smul_mem c hx) hf
  rintro _ ⟨n, α, h0, h1, rfl⟩
  exact (even_basis_cayley_package n h0 h1).2.1

theorem subspaceN0_le_opLA0_domain : subspaceN0 ≤ opLA0.domain := by
  rw [← map_subspaceM0_eq_subspaceN0]
  rintro _ ⟨f, hf, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact opLA0.domain.add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact opLA0.domain.smul_mem c hx) hf
  rintro _ ⟨n, α, h0, h1, rfl⟩
  exact (even_basis_cayley_package n h0 h1).2.2.1

theorem subspaceN1_le_opS1_domain : subspaceN1 ≤ opS1.domain := by
  rw [← map_subspaceM1_eq_subspaceN1]
  rintro _ ⟨f, hf, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact opS1.domain.add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact opS1.domain.smul_mem c hx) hf
  rintro _ ⟨n, α, h0, h1, rfl⟩
  exact (odd_basis_cayley_package n h0 h1).2.1

theorem subspaceN1_le_opLA1_domain : subspaceN1 ≤ opLA1.domain := by
  rw [← map_subspaceM1_eq_subspaceN1]
  rintro _ ⟨f, hf, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact opLA1.domain.add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact opLA1.domain.smul_mem c hx) hf
  rintro _ ⟨n, α, h0, h1, rfl⟩
  exact (odd_basis_cayley_package n h0 h1).2.2.1

private lemma symm_mem_subspaceM0 {φ : ell2} (hφ : φ ∈ subspaceN0) :
    wienerItoU.symm φ ∈ subspaceM0 := by
  rw [← map_subspaceM0_eq_subspaceN0] at hφ
  rcases hφ with ⟨f, hf, hfeq⟩
  change wienerItoU f = φ at hfeq
  rwa [← hfeq, wienerItoU.symm_apply_apply]

private lemma symm_mem_subspaceM1 {φ : ell2} (hφ : φ ∈ subspaceN1) :
    wienerItoU.symm φ ∈ subspaceM1 := by
  rw [← map_subspaceM1_eq_subspaceN1] at hφ
  rcases hφ with ⟨f, hf, hfeq⟩
  change wienerItoU f = φ at hfeq
  rwa [← hfeq, wienerItoU.symm_apply_apply]

/-- **Lemma 4.5 (`\label{uag}`, Part 1 — standard `opArctan`)**: for `φ ∈ 𝒩_0`,
`U (opArctan (q⁻¹ p)) (U* φ) = -(i / 2) log((a*)⁻¹ a) φ = -S_0 φ`. -/
theorem wienerItoU_opArctan_qInvP_eq {φ : ell2} (hφ : φ ∈ subspaceN0) :
    ∃ (hArc : wienerItoU.symm φ ∈ (opArctan opQInvP).domain) (hS0 : φ ∈ opS0.domain),
      wienerItoU (opArctan opQInvP ⟨wienerItoU.symm φ, hArc⟩) = -opS0 ⟨φ, hS0⟩ := by
  have hM0 : wienerItoU.symm φ ∈ subspaceM0 := symm_mem_subspaceM0 hφ
  refine ⟨subspaceM0_le_opArctan_qInvP_domain hM0, subspaceN0_le_opS0_domain hφ, ?_⟩
  set f := wienerItoU.symm φ
  have hf_eq : φ = wienerItoU f := (wienerItoU.apply_symm_apply φ).symm
  suffices h : ∀ g (hg : g ∈ subspaceM0),
      wienerItoU (opArctan opQInvP ⟨g, subspaceM0_le_opArctan_qInvP_domain hg⟩) =
        -opS0 ⟨wienerItoU g, subspaceN0_le_opS0_domain
          (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hg)⟩ by
    have := h f hM0
    simpa only [← hf_eq] using this
  intro g hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨n, α, h0, h1, rfl⟩
    exact (even_basis_cayley_package n h0 h1).2.2.2.1
  · have hz1 : (⟨0, subspaceM0_le_opArctan_qInvP_domain subspaceM0.zero_mem⟩ :
        (opArctan opQInvP).domain) = 0 := rfl
    have hz2 : (⟨wienerItoU 0, subspaceN0_le_opS0_domain
        (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem subspaceM0.zero_mem)⟩ :
        opS0.domain) = 0 := Subtype.ext (map_zero wienerItoU)
    rw [hz1, hz2, (opArctan opQInvP).map_zero, map_zero, opS0.map_zero, neg_zero]
  · intro x y hx hy ihx ihy
    have h1 : (⟨x + y, subspaceM0_le_opArctan_qInvP_domain (subspaceM0.add_mem hx hy)⟩ :
        (opArctan opQInvP).domain) =
        ⟨x, subspaceM0_le_opArctan_qInvP_domain hx⟩ +
          ⟨y, subspaceM0_le_opArctan_qInvP_domain hy⟩ := rfl
    have h2 : (⟨wienerItoU (x + y), subspaceN0_le_opS0_domain
        (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem (subspaceM0.add_mem hx hy))⟩ :
        opS0.domain) =
        ⟨wienerItoU x, subspaceN0_le_opS0_domain
          (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hx)⟩ +
        ⟨wienerItoU y, subspaceN0_le_opS0_domain
          (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hy)⟩ :=
      Subtype.ext (map_add wienerItoU x y)
    rw [h1, (opArctan opQInvP).map_add, map_add, ihx, ihy, h2, opS0.map_add, neg_add]
  · intro c x hx ihx
    have h1 : (⟨c • x, subspaceM0_le_opArctan_qInvP_domain (subspaceM0.smul_mem c hx)⟩ :
        (opArctan opQInvP).domain) = c • ⟨x, subspaceM0_le_opArctan_qInvP_domain hx⟩ := rfl
    have h2 : (⟨wienerItoU (c • x), subspaceN0_le_opS0_domain
        (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem (subspaceM0.smul_mem c hx))⟩ :
        opS0.domain) = c • ⟨wienerItoU x, subspaceN0_le_opS0_domain
          (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hx)⟩ :=
      Subtype.ext (map_smul wienerItoU c x)
    rw [h1, (opArctan opQInvP).map_smul, map_smul, ihx, h2, opS0.map_smul, smul_neg]

/-- **Lemma 4.5 (`\label{uag}`, Part 2 — standard `opArctan`)**: for `φ ∈ 𝒩_1`,
`U (opArctan (p q⁻¹)) (U* φ) = -(i / 2) log(a (a*)⁻¹) φ = -S_1 φ`. -/
theorem wienerItoU_opArctan_pQInv_eq {φ : ell2} (hφ : φ ∈ subspaceN1) :
    ∃ (hArc : wienerItoU.symm φ ∈ (opArctan opPQInv).domain) (hS1 : φ ∈ opS1.domain),
      wienerItoU (opArctan opPQInv ⟨wienerItoU.symm φ, hArc⟩) = -opS1 ⟨φ, hS1⟩ := by
  have hM1 : wienerItoU.symm φ ∈ subspaceM1 := symm_mem_subspaceM1 hφ
  refine ⟨subspaceM1_le_opArctan_pQInv_domain hM1, subspaceN1_le_opS1_domain hφ, ?_⟩
  set f := wienerItoU.symm φ
  have hf_eq : φ = wienerItoU f := (wienerItoU.apply_symm_apply φ).symm
  suffices h : ∀ g (hg : g ∈ subspaceM1),
      wienerItoU (opArctan opPQInv ⟨g, subspaceM1_le_opArctan_pQInv_domain hg⟩) =
        -opS1 ⟨wienerItoU g, subspaceN1_le_opS1_domain
          (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hg)⟩ by
    have := h f hM1
    simpa only [← hf_eq] using this
  intro g hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨n, α, h0, h1, rfl⟩
    exact (odd_basis_cayley_package n h0 h1).2.2.2.1
  · have hz1 : (⟨0, subspaceM1_le_opArctan_pQInv_domain subspaceM1.zero_mem⟩ :
        (opArctan opPQInv).domain) = 0 := rfl
    have hz2 : (⟨wienerItoU 0, subspaceN1_le_opS1_domain
        (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem subspaceM1.zero_mem)⟩ :
        opS1.domain) = 0 := Subtype.ext (map_zero wienerItoU)
    rw [hz1, hz2, (opArctan opPQInv).map_zero, map_zero, opS1.map_zero, neg_zero]
  · intro x y hx hy ihx ihy
    have h1 : (⟨x + y, subspaceM1_le_opArctan_pQInv_domain (subspaceM1.add_mem hx hy)⟩ :
        (opArctan opPQInv).domain) =
        ⟨x, subspaceM1_le_opArctan_pQInv_domain hx⟩ +
          ⟨y, subspaceM1_le_opArctan_pQInv_domain hy⟩ := rfl
    have h2 : (⟨wienerItoU (x + y), subspaceN1_le_opS1_domain
        (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem (subspaceM1.add_mem hx hy))⟩ :
        opS1.domain) =
        ⟨wienerItoU x, subspaceN1_le_opS1_domain
          (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hx)⟩ +
        ⟨wienerItoU y, subspaceN1_le_opS1_domain
          (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hy)⟩ :=
      Subtype.ext (map_add wienerItoU x y)
    rw [h1, (opArctan opPQInv).map_add, map_add, ihx, ihy, h2, opS1.map_add, neg_add]
  · intro c x hx ihx
    have h1 : (⟨c • x, subspaceM1_le_opArctan_pQInv_domain (subspaceM1.smul_mem c hx)⟩ :
        (opArctan opPQInv).domain) = c • ⟨x, subspaceM1_le_opArctan_pQInv_domain hx⟩ := rfl
    have h2 : (⟨wienerItoU (c • x), subspaceN1_le_opS1_domain
        (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem (subspaceM1.smul_mem c hx))⟩ :
        opS1.domain) = c • ⟨wienerItoU x, subspaceN1_le_opS1_domain
          (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hx)⟩ :=
      Subtype.ext (map_smul wienerItoU c x)
    rw [h1, (opArctan opPQInv).map_smul, map_smul, ihx, h2, opS1.map_smul, smul_neg]

/-- **Lemma 4.5 (`\label{uag}`, Definition 4.4 sign)**: `U h_0 U* = S_0` on `𝒩_0`. -/
theorem wienerItoU_opH0_eq_opS0 {φ : ell2} (hφ : φ ∈ subspaceN0) :
    ∃ (h0 : wienerItoU.symm φ ∈ opH0.domain) (hS0 : φ ∈ opS0.domain),
      wienerItoU (opH0 ⟨wienerItoU.symm φ, h0⟩) = opS0 ⟨φ, hS0⟩ := by
  obtain ⟨hArc, hS0, heq⟩ := wienerItoU_opArctan_qInvP_eq hφ
  refine ⟨hArc, hS0, ?_⟩
  change wienerItoU (-opArctan opQInvP ⟨wienerItoU.symm φ, hArc⟩) = opS0 ⟨φ, hS0⟩
  rw [map_neg, heq, neg_neg]

/-- **Lemma 4.5 (`\label{uag}`, Definition 4.4 sign)**: `U h_1 U* = S_1` on `𝒩_1`. -/
theorem wienerItoU_opH1_eq_opS1 {φ : ell2} (hφ : φ ∈ subspaceN1) :
    ∃ (h1 : wienerItoU.symm φ ∈ opH1.domain) (hS1 : φ ∈ opS1.domain),
      wienerItoU (opH1 ⟨wienerItoU.symm φ, h1⟩) = opS1 ⟨φ, hS1⟩ := by
  obtain ⟨hArc, hS1, heq⟩ := wienerItoU_opArctan_pQInv_eq hφ
  refine ⟨hArc, hS1, ?_⟩
  change wienerItoU (-opArctan opPQInv ⟨wienerItoU.symm φ, hArc⟩) = opS1 ⟨φ, hS1⟩
  rw [map_neg, heq, neg_neg]

/-- **Theorem 4.9 (`\label{ang}`, eq. `SS`)**: `S_0 = L_{A0}` on `𝒩_0`. -/
theorem opS0_eq_opLA0_on_N0 {φ : ell2} (hφ : φ ∈ subspaceN0) :
    opS0 ⟨φ, subspaceN0_le_opS0_domain hφ⟩ = opLA0 ⟨φ, subspaceN0_le_opLA0_domain hφ⟩ := by
  have hM0 : wienerItoU.symm φ ∈ subspaceM0 := symm_mem_subspaceM0 hφ
  suffices h : ∀ g (hg : g ∈ subspaceM0),
      opS0 ⟨wienerItoU g, subspaceN0_le_opS0_domain
        (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hg)⟩ =
      opLA0 ⟨wienerItoU g, subspaceN0_le_opLA0_domain
        (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hg)⟩ by
    have := h (wienerItoU.symm φ) hM0
    simpa only [wienerItoU.apply_symm_apply] using this
  intro g hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨n, α, h0, h1, rfl⟩
    exact (even_basis_cayley_package n h0 h1).2.2.2.2.1
  · have hz1 : (⟨wienerItoU 0, subspaceN0_le_opS0_domain
        (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem subspaceM0.zero_mem)⟩ :
        opS0.domain) = 0 := Subtype.ext (map_zero wienerItoU)
    have hz2 : (⟨wienerItoU 0, subspaceN0_le_opLA0_domain
        (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem subspaceM0.zero_mem)⟩ :
        opLA0.domain) = 0 := Subtype.ext (map_zero wienerItoU)
    rw [hz1, hz2, opS0.map_zero, opLA0.map_zero]
  · intro x y hx hy ihx ihy
    have h1 : (⟨wienerItoU (x + y), subspaceN0_le_opS0_domain
        (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem (subspaceM0.add_mem hx hy))⟩ :
        opS0.domain) =
        ⟨wienerItoU x, subspaceN0_le_opS0_domain
          (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hx)⟩ +
        ⟨wienerItoU y, subspaceN0_le_opS0_domain
          (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hy)⟩ :=
      Subtype.ext (map_add wienerItoU x y)
    have h2 : (⟨wienerItoU (x + y), subspaceN0_le_opLA0_domain
        (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem (subspaceM0.add_mem hx hy))⟩ :
        opLA0.domain) =
        ⟨wienerItoU x, subspaceN0_le_opLA0_domain
          (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hx)⟩ +
        ⟨wienerItoU y, subspaceN0_le_opLA0_domain
          (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hy)⟩ :=
      Subtype.ext (map_add wienerItoU x y)
    rw [h1, h2, opS0.map_add, opLA0.map_add, ihx, ihy]
  · intro c x hx ihx
    have h1 : (⟨wienerItoU (c • x), subspaceN0_le_opS0_domain
        (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem (subspaceM0.smul_mem c hx))⟩ :
        opS0.domain) = c • ⟨wienerItoU x, subspaceN0_le_opS0_domain
          (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hx)⟩ :=
      Subtype.ext (map_smul wienerItoU c x)
    have h2 : (⟨wienerItoU (c • x), subspaceN0_le_opLA0_domain
        (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem (subspaceM0.smul_mem c hx))⟩ :
        opLA0.domain) = c • ⟨wienerItoU x, subspaceN0_le_opLA0_domain
          (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hx)⟩ :=
      Subtype.ext (map_smul wienerItoU c x)
    rw [h1, h2, opS0.map_smul, opLA0.map_smul, ihx]

/-- **Theorem 4.9 (`\label{ang}`, eq. `SSS`)**: `S_1 = L_{A1}` on `𝒩_1`. -/
theorem opS1_eq_opLA1_on_N1 {φ : ell2} (hφ : φ ∈ subspaceN1) :
    opS1 ⟨φ, subspaceN1_le_opS1_domain hφ⟩ = opLA1 ⟨φ, subspaceN1_le_opLA1_domain hφ⟩ := by
  have hM1 : wienerItoU.symm φ ∈ subspaceM1 := symm_mem_subspaceM1 hφ
  suffices h : ∀ g (hg : g ∈ subspaceM1),
      opS1 ⟨wienerItoU g, subspaceN1_le_opS1_domain
        (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hg)⟩ =
      opLA1 ⟨wienerItoU g, subspaceN1_le_opLA1_domain
        (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hg)⟩ by
    have := h (wienerItoU.symm φ) hM1
    simpa only [wienerItoU.apply_symm_apply] using this
  intro g hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨n, α, h0, h1, rfl⟩
    exact (odd_basis_cayley_package n h0 h1).2.2.2.2.1
  · have hz1 : (⟨wienerItoU 0, subspaceN1_le_opS1_domain
        (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem subspaceM1.zero_mem)⟩ :
        opS1.domain) = 0 := Subtype.ext (map_zero wienerItoU)
    have hz2 : (⟨wienerItoU 0, subspaceN1_le_opLA1_domain
        (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem subspaceM1.zero_mem)⟩ :
        opLA1.domain) = 0 := Subtype.ext (map_zero wienerItoU)
    rw [hz1, hz2, opS1.map_zero, opLA1.map_zero]
  · intro x y hx hy ihx ihy
    have h1 : (⟨wienerItoU (x + y), subspaceN1_le_opS1_domain
        (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem (subspaceM1.add_mem hx hy))⟩ :
        opS1.domain) =
        ⟨wienerItoU x, subspaceN1_le_opS1_domain
          (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hx)⟩ +
        ⟨wienerItoU y, subspaceN1_le_opS1_domain
          (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hy)⟩ :=
      Subtype.ext (map_add wienerItoU x y)
    have h2 : (⟨wienerItoU (x + y), subspaceN1_le_opLA1_domain
        (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem (subspaceM1.add_mem hx hy))⟩ :
        opLA1.domain) =
        ⟨wienerItoU x, subspaceN1_le_opLA1_domain
          (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hx)⟩ +
        ⟨wienerItoU y, subspaceN1_le_opLA1_domain
          (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hy)⟩ :=
      Subtype.ext (map_add wienerItoU x y)
    rw [h1, h2, opS1.map_add, opLA1.map_add, ihx, ihy]
  · intro c x hx ihx
    have h1 : (⟨wienerItoU (c • x), subspaceN1_le_opS1_domain
        (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem (subspaceM1.smul_mem c hx))⟩ :
        opS1.domain) = c • ⟨wienerItoU x, subspaceN1_le_opS1_domain
          (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hx)⟩ :=
      Subtype.ext (map_smul wienerItoU c x)
    have h2 : (⟨wienerItoU (c • x), subspaceN1_le_opLA1_domain
        (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem (subspaceM1.smul_mem c hx))⟩ :
        opLA1.domain) = c • ⟨wienerItoU x, subspaceN1_le_opLA1_domain
          (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hx)⟩ :=
      Subtype.ext (map_smul wienerItoU c x)
    rw [h1, h2, opS1.map_smul, opLA1.map_smul, ihx]

/-- **Theorem 4.9 (`\label{ang}`, eq. `uag1`)**: `U h_0 U* = L_{A0}` on `𝒩_0`. -/
theorem wienerItoU_opH0_eq_opLA0 {φ : ell2} (hφ : φ ∈ subspaceN0) :
    ∃ (h0 : wienerItoU.symm φ ∈ opH0.domain) (hLA0 : φ ∈ opLA0.domain),
      wienerItoU (opH0 ⟨wienerItoU.symm φ, h0⟩) = opLA0 ⟨φ, hLA0⟩ := by
  obtain ⟨h0, hS0, heq⟩ := wienerItoU_opH0_eq_opS0 hφ
  exact ⟨h0, subspaceN0_le_opLA0_domain hφ, heq.trans (opS0_eq_opLA0_on_N0 hφ)⟩

/-- **Theorem 4.9 (`\label{ang}`, eq. `uag2`)**: `U h_1 U* = L_{A1}` on `𝒩_1`. -/
theorem wienerItoU_opH1_eq_opLA1 {φ : ell2} (hφ : φ ∈ subspaceN1) :
    ∃ (h1 : wienerItoU.symm φ ∈ opH1.domain) (hLA1 : φ ∈ opLA1.domain),
      wienerItoU (opH1 ⟨wienerItoU.symm φ, h1⟩) = opLA1 ⟨φ, hLA1⟩ := by
  obtain ⟨h1, hS1, heq⟩ := wienerItoU_opH1_eq_opS1 hφ
  exact ⟨h1, subspaceN1_le_opLA1_domain hφ, heq.trans (opS1_eq_opLA1_on_N1 hφ)⟩

theorem tendsto_oneSub_shiftB0CLM_pow_zero_on_N0 {φ : ell2} (hφ : φ ∈ subspaceN0) :
    Tendsto (fun K : ℕ ↦ ((ContinuousLinearMap.id ℂ ell2 - shiftB0CLM) ^ K) φ) atTop (𝓝 0) := by
  rw [← map_subspaceM0_eq_subspaceN0] at hφ
  rcases hφ with ⟨f, hf, rfl⟩
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hf
  · rintro _ ⟨n, α, h0, h1, rfl⟩
    exact (even_basis_cayley_package n h0 h1).2.2.2.2.2
  · intro x y _ _ ihx ihy
    simpa only [map_add, add_zero] using ihx.add ihy
  · intro c x _ ihx
    simpa only [map_smul, smul_zero] using ihx.const_smul c

theorem tendsto_oneSub_shiftB1CLM_pow_zero_on_N1 {φ : ell2} (hφ : φ ∈ subspaceN1) :
    Tendsto (fun K : ℕ ↦ ((ContinuousLinearMap.id ℂ ell2 - shiftB1CLM) ^ K) φ) atTop (𝓝 0) := by
  rw [← map_subspaceM1_eq_subspaceN1] at hφ
  rcases hφ with ⟨f, hf, rfl⟩
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hf
  · rintro _ ⟨n, α, h0, h1, rfl⟩
    exact (odd_basis_cayley_package n h0 h1).2.2.2.2.2
  · intro x y _ _ ihx ihy
    simpa only [map_add, add_zero] using ihx.add ihy
  · intro c x _ ihx
    simpa only [map_smul, smul_zero] using ihx.const_smul c

end Lemma45AndTheorem48

/-! ### 3. Telescoping Commutator Lemma & CCR Identities on `𝒩_0, 𝒩_1, ℳ_0, ℳ_1` -/

section TelescopingCommutator

/-- Closedness of the number operator `N` on `ℓ²(ℕ)`: if `x k → L` and `N (x k) → W` in `ℓ²(ℕ)`,
then `L ∈ D(N)` and `N L = W`. -/
theorem numberOp_closed {x : ℕ → ell2} {hx : ∀ k : ℕ, x k ∈ numberOp.domain} {L W : ell2}
    (hxL : Tendsto x atTop (𝓝 L))
    (hNxW : Tendsto (fun k : ℕ ↦ numberOp ⟨x k, hx k⟩) atTop (𝓝 W)) :
    ∃ hL : L ∈ numberOp.domain, numberOp ⟨L, hL⟩ = W := by
  have heval : ∀ n : ℕ, (n : ℂ) * L n = W n := fun n ↦ by
    have hcont : Continuous (fun φ : ell2 ↦ φ n) :=
      (continuous_const.inner continuous_id).congr (fun φ ↦ inner_xi_apply n φ)
    have h1 : Tendsto (fun k : ℕ ↦ (n : ℂ) * (x k) n) atTop (𝓝 ((n : ℂ) * L n)) :=
      ((hcont.tendsto L).comp hxL).const_mul (n : ℂ)
    have h2 : Tendsto (fun k : ℕ ↦ (n : ℂ) * (x k) n) atTop (𝓝 (W n)) := by
      have := (hcont.tendsto W).comp hNxW
      refine this.congr fun k ↦ ?_
      exact numberOp_apply ⟨x k, hx k⟩ n
    exact tendsto_nhds_unique h1 h2
  have hL : L ∈ numberOp.domain := by
    rw [mem_numberOp_domain_iff]
    refine (ell2_summable_norm_sq W).congr fun n ↦ ?_
    rw [← heval n, norm_mul, mul_pow, Complex.norm_natCast]
  refine ⟨hL, ?_⟩
  ext n
  rw [numberOp_apply ⟨L, hL⟩ n, heval n]

/-- **Telescoping commutator theorem**: if `B : ell2 →L[ℂ] ell2` preserves `D(N)` and obeys
`[N, B] = -m B` on `D(N)`, then for any `v ∈ D(N)` with `v ∈ D(log B)`, `N v ∈ D(log B)`, and
`(1 - B)^K v → 0`, we have `log B v ∈ D(N)` and `[N, log B] v = -m v`. -/
theorem opComm_numberOp_opLog_of_shift {B : ell2 →L[ℂ] ell2} {m : ℕ}
    (hB_dom : ∀ v ∈ numberOp.domain, B v ∈ numberOp.domain)
    (hNB : ∀ (v : ell2) (hv : v ∈ numberOp.domain),
      numberOp ⟨B v, hB_dom v hv⟩ - B (numberOp ⟨v, hv⟩) = (-(m : ℂ)) • B v)
    {v : ell2} (hvN : v ∈ numberOp.domain)
    (hvLog : v ∈ (opLog (B.toLinearMap.toPMap ⊤)).domain)
    (hNvLog : numberOp ⟨v, hvN⟩ ∈ (opLog (B.toLinearMap.toPMap ⊤)).domain)
    (hzero : Tendsto (fun K : ℕ ↦ ((ContinuousLinearMap.id ℂ ell2 - B) ^ K) v) atTop (𝓝 0)) :
    ∃ hcomm : v ∈ (opComm numberOp (opLog (B.toLinearMap.toPMap ⊤))).domain,
      opComm numberOp (opLog (B.toLinearMap.toPMap ⊤)) ⟨v, hcomm⟩ = (-(m : ℂ)) • v := by
  let Bpmap : ell2 →ₗ.[ℂ] ell2 := B.toLinearMap.toPMap ⊤
  let Cclm : ell2 →L[ℂ] ell2 := ContinuousLinearMap.id ℂ ell2 - B
  have hC_dom : ∀ w ∈ numberOp.domain, Cclm w ∈ numberOp.domain := fun w hw ↦
    numberOp.domain.sub_mem hw (hB_dom w hw)
  have hNC : ∀ (w : ell2) (hw : w ∈ numberOp.domain),
      numberOp ⟨Cclm w, hC_dom w hw⟩ - Cclm (numberOp ⟨w, hw⟩) = (m : ℂ) • (w - Cclm w) := by
    intro w hw
    have h1 : numberOp ⟨Cclm w, hC_dom w hw⟩ =
        numberOp ⟨w, hw⟩ - numberOp ⟨B w, hB_dom w hw⟩ := by
      have hsub : (⟨Cclm w, hC_dom w hw⟩ : numberOp.domain) =
          ⟨w, hw⟩ - ⟨B w, hB_dom w hw⟩ := rfl
      rw [hsub, numberOp.map_sub]
    have h2 : Cclm (numberOp ⟨w, hw⟩) = numberOp ⟨w, hw⟩ - B (numberOp ⟨w, hw⟩) := rfl
    have h3 : w - Cclm w = B w := by change w - (w - B w) = B w; abel
    rw [h1, h2, h3]
    have hNBw := hNB w hw
    have hneg := congrArg (- ·) hNBw
    rw [neg_sub, neg_smul, neg_neg] at hneg
    calc numberOp ⟨w, hw⟩ - numberOp ⟨B w, hB_dom w hw⟩ -
            (numberOp ⟨w, hw⟩ - B (numberOp ⟨w, hw⟩))
        = B (numberOp ⟨w, hw⟩) - numberOp ⟨B w, hB_dom w hw⟩ := by abel
      _ = (m : ℂ) • B w := hneg
  have hCpow_dom : ∀ (k : ℕ) (w : ell2), w ∈ numberOp.domain → (Cclm ^ k) w ∈ numberOp.domain := by
    intro k
    induction k with
    | zero => intro w hw; simpa using hw
    | succ k ih =>
      intro w hw
      rw [pow_succ, mul_apply_eq_comp]
      exact ih (Cclm w) (hC_dom w hw)
  have hNCpow : ∀ (k : ℕ) (w : ell2) (hw : w ∈ numberOp.domain),
      numberOp ⟨(Cclm ^ (k + 1)) w, hCpow_dom (k + 1) w hw⟩ - (Cclm ^ (k + 1)) (numberOp ⟨w, hw⟩) =
        (((k + 1 : ℕ) : ℂ) * (m : ℂ)) • ((Cclm ^ k) w - (Cclm ^ (k + 1)) w) := by
    intro k
    induction k with
    | zero =>
      intro w hw
      simpa [pow_one] using hNC w hw
    | succ k ih =>
      intro w hw
      have hC_step : (Cclm ^ (k + 1 + 1)) w = Cclm ((Cclm ^ (k + 1)) w) := by
        rw [pow_succ', mul_apply_eq_comp]
      have hC_stepN : (Cclm ^ (k + 1 + 1)) (numberOp ⟨w, hw⟩) =
          Cclm ((Cclm ^ (k + 1)) (numberOp ⟨w, hw⟩)) := by
        rw [pow_succ', mul_apply_eq_comp]
      have hsub : (⟨(Cclm ^ (k + 1 + 1)) w, hCpow_dom (k + 1 + 1) w hw⟩ : numberOp.domain) =
          ⟨Cclm ((Cclm ^ (k + 1)) w), hC_dom _ (hCpow_dom (k + 1) w hw)⟩ := Subtype.ext hC_step
      rw [hsub, hC_stepN]
      have h1 := hNC ((Cclm ^ (k + 1)) w) (hCpow_dom (k + 1) w hw)
      have h2 := congrArg Cclm (ih w hw)
      rw [map_sub, map_smul, map_sub] at h2
      have h2a : Cclm ((Cclm ^ k) w) = (Cclm ^ (k + 1)) w := by
        rw [pow_succ', mul_apply_eq_comp]
      have h2b : Cclm ((Cclm ^ (k + 1)) w) = (Cclm ^ (k + 1 + 1)) w := hC_step.symm
      rw [h2a, h2b] at h2
      have h1' : numberOp ⟨Cclm ((Cclm ^ (k + 1)) w), hC_dom _ (hCpow_dom (k + 1) w hw)⟩ -
          Cclm (numberOp ⟨(Cclm ^ (k + 1)) w, hCpow_dom (k + 1) w hw⟩) =
          (m : ℂ) • ((Cclm ^ (k + 1)) w - (Cclm ^ (k + 1 + 1)) w) := by
        simpa only [← h2b] using h1
      calc numberOp ⟨Cclm ((Cclm ^ (k + 1)) w), hC_dom _ (hCpow_dom (k + 1) w hw)⟩ -
              Cclm ((Cclm ^ (k + 1)) (numberOp ⟨w, hw⟩))
          = (numberOp ⟨Cclm ((Cclm ^ (k + 1)) w), hC_dom _ (hCpow_dom (k + 1) w hw)⟩ -
              Cclm (numberOp ⟨(Cclm ^ (k + 1)) w, hCpow_dom (k + 1) w hw⟩)) +
            (Cclm (numberOp ⟨(Cclm ^ (k + 1)) w, hCpow_dom (k + 1) w hw⟩) -
              Cclm ((Cclm ^ (k + 1)) (numberOp ⟨w, hw⟩))) := by abel
        _ = (m : ℂ) • ((Cclm ^ (k + 1)) w - (Cclm ^ (k + 1 + 1)) w) +
            (((k + 1 : ℕ) : ℂ) * (m : ℂ)) • ((Cclm ^ (k + 1)) w - (Cclm ^ (k + 1 + 1)) w) := by
              rw [h1', h2]
        _ = (((k + 1 + 1 : ℕ) : ℂ) * (m : ℂ)) • ((Cclm ^ (k + 1)) w - (Cclm ^ (k + 1 + 1)) w) := by
              rw [← add_smul]; congr 1; push_cast; ring
  have hBpow_dom : ∀ (k : ℕ) (w : ell2), w ∈ ((oneSubOp Bpmap).pow k).domain := by
    intro k
    induction k with
    | zero =>
      intro w; rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
    | succ k ih =>
      intro w; rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
      exact ⟨by simp [Bpmap], ih _⟩
  have hBpow_eq : ∀ (k : ℕ) (w : ell2),
      (oneSubOp Bpmap).pow k ⟨w, hBpow_dom k w⟩ = (Cclm ^ k) w := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w; rw [LinearPMap.pow_succ_apply, ih]
      change (Cclm ^ k) (Cclm w) = (Cclm ^ (k + 1)) w
      rw [pow_succ, mul_apply_eq_comp]
  let S : ℕ → ell2 → ell2 := fun K w ↦
    ∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (Cclm ^ (k + 1)) w
  have hS_dom : ∀ K : ℕ, S K v ∈ numberOp.domain := fun K ↦
    numberOp.domain.sum_mem fun k _ ↦ numberOp.domain.smul_mem _ (hCpow_dom (k + 1) v hvN)
  have htele_all : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, ((Cclm ^ k) v - (Cclm ^ (k + 1)) v) = v - (Cclm ^ K) v := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      abel
  have hS_comm : ∀ K : ℕ,
      numberOp ⟨S K v, hS_dom K⟩ - S K (numberOp ⟨v, hvN⟩) =
        (-(m : ℂ)) • (v - (Cclm ^ K) v) := by
    intro K
    have hsub : (⟨S K v, hS_dom K⟩ : numberOp.domain) =
        ∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) •
          ⟨(Cclm ^ (k + 1)) v, hCpow_dom (k + 1) v hvN⟩ := by
      apply Subtype.ext; simp [S]
    rw [hsub, show numberOp (∑ k ∈ Finset.range K, (-(((k + 1 : ℕ) : ℂ)⁻¹)) •
          ⟨(Cclm ^ (k + 1)) v, hCpow_dom (k + 1) v hvN⟩) =
        ∑ k ∈ Finset.range K, numberOp ((-(((k + 1 : ℕ) : ℂ)⁻¹)) •
          ⟨(Cclm ^ (k + 1)) v, hCpow_dom (k + 1) v hvN⟩) from map_sum numberOp.toFun _ _]
    dsimp only [S]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range K,
        numberOp ((-(((k + 1 : ℕ) : ℂ)⁻¹)) • ⟨(Cclm ^ (k + 1)) v, hCpow_dom (k + 1) v hvN⟩) -
          (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (Cclm ^ (k + 1)) (numberOp ⟨v, hvN⟩) =
        (-(m : ℂ)) • ((Cclm ^ k) v - (Cclm ^ (k + 1)) v) := by
      intro k _
      rw [numberOp.map_smul, ← smul_sub, hNCpow k v hvN, smul_smul]
      congr 1
      have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hk1]
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, htele_all K]
  obtain ⟨hdomLv, Lv, hLv⟩ := hvLog
  obtain ⟨hdomMNv, MNv, hMNv⟩ := hNvLog
  have hLv_eq : opLog Bpmap ⟨v, ⟨hdomLv, Lv, hLv⟩⟩ = Lv :=
    opSeries_apply_eq
      (T := fun k ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1))
      hdomLv hLv
  have hMNv_eq : opLog Bpmap ⟨numberOp ⟨v, hvN⟩, ⟨hdomMNv, MNv, hMNv⟩⟩ = MNv :=
    opSeries_apply_eq
      (T := fun k ↦ (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1))
      hdomMNv hMNv
  have hSv_tendsto : Tendsto (fun K ↦ S K v) atTop (𝓝 Lv) := by
    refine hLv.congr fun K ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    change (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1) ⟨v, _⟩ =
      (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (Cclm ^ (k + 1)) v
    rw [hBpow_eq]
  have hSNv_tendsto : Tendsto (fun K ↦ S K (numberOp ⟨v, hvN⟩)) atTop (𝓝 MNv) := by
    refine hMNv.congr fun K ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    change (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (oneSubOp Bpmap).pow (k + 1) ⟨numberOp ⟨v, hvN⟩, _⟩ =
      (-(((k + 1 : ℕ) : ℂ)⁻¹)) • (Cclm ^ (k + 1)) (numberOp ⟨v, hvN⟩)
    rw [hBpow_eq]
  have hNSv_tendsto : Tendsto (fun K ↦ numberOp ⟨S K v, hS_dom K⟩) atTop
      (𝓝 (MNv + (-(m : ℂ)) • v)) := by
    have hrew : ∀ K, numberOp ⟨S K v, hS_dom K⟩ =
        S K (numberOp ⟨v, hvN⟩) + (-(m : ℂ)) • (v - (Cclm ^ K) v) := fun K ↦
      eq_add_of_sub_eq' (hS_comm K)
    simp_rw [hrew]
    have h1 : Tendsto (fun K ↦ v - (Cclm ^ K) v) atTop (𝓝 v) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hzero
    exact hSNv_tendsto.add (h1.const_smul (-(m : ℂ)))
  obtain ⟨hLv_dom, hNLv_eq⟩ := numberOp_closed hSv_tendsto hNSv_tendsto
  have hcomm_dom : v ∈ (opComm numberOp (opLog Bpmap)).domain := by
    rw [mem_opComm_domain_iff]
    refine ⟨⟨⟨hdomLv, Lv, hLv⟩, ?_⟩, ⟨hvN, ⟨hdomMNv, MNv, hMNv⟩⟩⟩
    rwa [hLv_eq]
  refine ⟨hcomm_dom, ?_⟩
  rw [opComm_apply (mem_opComm_domain_iff.mp hcomm_dom).1.1
    (mem_opComm_domain_iff.mp hcomm_dom).1.2
    (mem_opComm_domain_iff.mp hcomm_dom).2.1
    (mem_opComm_domain_iff.mp hcomm_dom).2.2]
  have h1 : numberOp ⟨opLog Bpmap ⟨v, (mem_opComm_domain_iff.mp hcomm_dom).1.1⟩,
      (mem_opComm_domain_iff.mp hcomm_dom).1.2⟩ = MNv + (-(m : ℂ)) • v := by
    have hsub : (⟨opLog Bpmap ⟨v, (mem_opComm_domain_iff.mp hcomm_dom).1.1⟩,
        (mem_opComm_domain_iff.mp hcomm_dom).1.2⟩ : numberOp.domain) = ⟨Lv, hLv_dom⟩ :=
      Subtype.ext hLv_eq
    rw [hsub, hNLv_eq]
  have h2 : opLog Bpmap ⟨numberOp ⟨v, (mem_opComm_domain_iff.mp hcomm_dom).2.1⟩,
      (mem_opComm_domain_iff.mp hcomm_dom).2.2⟩ = MNv := hMNv_eq
  rw [h1, h2]
  abel

private lemma shiftB0CLM_mem_numberOp_domain {v : ell2} (hv : v ∈ numberOp.domain) :
    shiftB0CLM v ∈ numberOp.domain := by
  rw [mem_numberOp_domain_iff]
  have hsum := ((summable_nat_add_iff 2).mpr (mem_numberOp_domain_iff.mp hv)).mul_left 2
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [shiftB0CLM_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ 2 ≤ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : (n : ℝ) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hmul : (n : ℝ) ^ 2 * Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ 2 ≤
      ((n + 2 : ℕ) : ℝ) ^ 2 * 2 := mul_le_mul h2 h1 (sq_nonneg _) (sq_nonneg _)
  calc (n : ℝ) ^ 2 * (Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ 2 * ‖v (n + 2)‖ ^ 2)
      = ((n : ℝ) ^ 2 * Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ 2) * ‖v (n + 2)‖ ^ 2 := by ring
    _ ≤ (((n + 2 : ℕ) : ℝ) ^ 2 * 2) * ‖v (n + 2)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    _ = 2 * (((n + 2 : ℕ) : ℝ) ^ 2 * ‖v (n + 2)‖ ^ 2) := by ring

private lemma shiftB0CLM_comm_numberOp :
    (∀ v ∈ numberOp.domain, shiftB0CLM v ∈ numberOp.domain) ∧
      ∀ (v : ell2) (hv : v ∈ numberOp.domain),
        numberOp ⟨shiftB0CLM v, shiftB0CLM_mem_numberOp_domain hv⟩ -
          shiftB0CLM (numberOp ⟨v, hv⟩) = (-((2 : ℕ) : ℂ)) • shiftB0CLM v := by
  refine ⟨fun _ hv ↦ shiftB0CLM_mem_numberOp_domain hv, fun v hv ↦ ?_⟩
  ext n
  rw [lp.coeFn_sub, Pi.sub_apply, numberOp_apply, shiftB0CLM_apply, shiftB0CLM_apply,
    numberOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, shiftB0CLM_apply]
  push_cast; ring

private lemma shiftB1CLM_mem_numberOp_domain {v : ell2} (hv : v ∈ numberOp.domain) :
    shiftB1CLM v ∈ numberOp.domain := by
  rw [mem_numberOp_domain_iff]
  have hsum := (summable_nat_add_iff 2).mpr (mem_numberOp_domain_iff.mp hv)
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [shiftB1CLM_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have h2 : (n : ℝ) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hmul : (n : ℝ) ^ 2 * Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ 2 ≤
      ((n + 2 : ℕ) : ℝ) ^ 2 * 1 := mul_le_mul h2 h1 (sq_nonneg _) (sq_nonneg _)
  calc (n : ℝ) ^ 2 * (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ 2 * ‖v (n + 2)‖ ^ 2)
      = ((n : ℝ) ^ 2 * Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ 2) * ‖v (n + 2)‖ ^ 2 := by ring
    _ ≤ (((n + 2 : ℕ) : ℝ) ^ 2 * 1) * ‖v (n + 2)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    _ = ((n + 2 : ℕ) : ℝ) ^ 2 * ‖v (n + 2)‖ ^ 2 := by ring

private lemma shiftB1CLM_comm_numberOp :
    (∀ v ∈ numberOp.domain, shiftB1CLM v ∈ numberOp.domain) ∧
      ∀ (v : ell2) (hv : v ∈ numberOp.domain),
        numberOp ⟨shiftB1CLM v, shiftB1CLM_mem_numberOp_domain hv⟩ -
          shiftB1CLM (numberOp ⟨v, hv⟩) = (-((2 : ℕ) : ℂ)) • shiftB1CLM v := by
  refine ⟨fun _ hv ↦ shiftB1CLM_mem_numberOp_domain hv, fun v hv ↦ ?_⟩
  ext n
  rw [lp.coeFn_sub, Pi.sub_apply, numberOp_apply, shiftB1CLM_apply, shiftB1CLM_apply,
    numberOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, shiftB1CLM_apply]
  push_cast; ring

private lemma numberOp_eq_creatOp_annihOp {φ : ell2} (h1 : φ ∈ annihOp.domain)
    (h2 : annihOp ⟨φ, h1⟩ ∈ creatOp.domain) :
    ∃ hN : φ ∈ numberOp.domain, numberOp ⟨φ, hN⟩ = creatOp ⟨annihOp ⟨φ, h1⟩, h2⟩ := by
  have hcoord : ∀ n : ℕ, creatOp ⟨annihOp ⟨φ, h1⟩, h2⟩ n = (n : ℂ) * φ n := fun n ↦ by
    cases n with
    | zero => simp [creatOp_apply_zero]
    | succ k =>
      rw [creatOp_apply_succ, annihOp_apply, ← mul_assoc]
      have hsq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      have hsqC : (Real.sqrt ((k : ℝ) + 1) : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ) =
          ((k + 1 : ℕ) : ℂ) := by exact_mod_cast hsq
      rw [hsqC]
  have hN : φ ∈ numberOp.domain := by
    rw [mem_numberOp_domain_iff]
    refine (ell2_summable_norm_sq (creatOp ⟨annihOp ⟨φ, h1⟩, h2⟩)).congr fun n ↦ ?_
    rw [hcoord n, norm_mul, mul_pow, Complex.norm_natCast]
  refine ⟨hN, ?_⟩
  ext n; rw [numberOp_apply ⟨φ, hN⟩ n, hcoord n]

/-- `N` leaves `𝒩_0` invariant: `𝒩_0 ≤ D(N)` and `N (𝒩_0) ≤ 𝒩_0`. -/
theorem numberOp_maps_subspaceN0 :
    ∃ hN : subspaceN0 ≤ numberOp.domain,
      ∀ φ (hφ : φ ∈ subspaceN0), numberOp ⟨φ, hN hφ⟩ ∈ subspaceN0 := by
  have hgen : ∀ (n : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1),
      ∃ hN : wienerItoU (gaussPolyLp (2 * n) h0) ∈ numberOp.domain,
        numberOp ⟨wienerItoU (gaussPolyLp (2 * n) h0), hN⟩ ∈ subspaceN0 := by
    intro n α h0 h1
    have ha := annihOp_wienerItoU_gaussPolyLp (2 * n) h0
    have hcdom : annihOp ⟨wienerItoU (gaussPolyLp (2 * n) h0),
        wienerItoU_gaussPolyLp_mem_annihOp_domain (2 * n) h0⟩ ∈ creatOp.domain := by
      rw [ha]
      exact creatOp.domain.add_mem
        (creatOp.domain.smul_mem _ (wienerItoU_gaussPolyLp_mem_creatOp_domain _ h0))
        (creatOp.domain.smul_mem _ (wienerItoU_gaussPolyLp_mem_creatOp_domain _ h0))
    obtain ⟨hN, hNeq⟩ := numberOp_eq_creatOp_annihOp
      (wienerItoU_gaussPolyLp_mem_annihOp_domain (2 * n) h0) hcdom
    refine ⟨hN, ?_⟩
    rw [hNeq]
    have hsub : (⟨annihOp ⟨wienerItoU (gaussPolyLp (2 * n) h0),
        wienerItoU_gaussPolyLp_mem_annihOp_domain (2 * n) h0⟩, hcdom⟩ : creatOp.domain) =
        (((1 - α) / Real.sqrt 2 : ℝ) : ℂ) •
          ⟨wienerItoU (gaussPolyLp (2 * n + 1) h0),
            wienerItoU_gaussPolyLp_mem_creatOp_domain _ h0⟩ +
        ((((2 * n : ℕ) : ℝ) / Real.sqrt 2 : ℝ) : ℂ) •
          ⟨wienerItoU (gaussPolyLp (2 * n - 1) h0),
            wienerItoU_gaussPolyLp_mem_creatOp_domain _ h0⟩ := Subtype.ext ha
    rw [hsub, creatOp.map_add, creatOp.map_smul, creatOp.map_smul,
      creatOp_wienerItoU_gaussPolyLp (2 * n + 1) h0,
      creatOp_wienerItoU_gaussPolyLp (2 * n - 1) h0]
    have hmem : ∀ j : ℕ, wienerItoU (gaussPolyLp (2 * j) h0) ∈ subspaceN0 := fun j ↦ by
      rw [← map_subspaceM0_eq_subspaceN0]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, α, h0, h1, rfl⟩)
    have h1m : wienerItoU (gaussPolyLp (2 * n + 1 + 1) h0) ∈ subspaceN0 := by
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]; exact hmem (n + 1)
    have h2m : wienerItoU (gaussPolyLp (2 * n + 1 - 1) h0) ∈ subspaceN0 := by
      rw [Nat.add_sub_cancel]; exact hmem n
    refine subspaceN0.add_mem
      (subspaceN0.smul_mem _ (subspaceN0.sub_mem (subspaceN0.smul_mem _ h1m)
        (subspaceN0.smul_mem _ h2m))) ?_
    cases n with
    | zero => simp
    | succ k =>
      have h3m : wienerItoU (gaussPolyLp (2 * (k + 1) - 1 + 1) h0) ∈ subspaceN0 := by
        rw [show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega]; exact hmem (k + 1)
      have h4m : wienerItoU (gaussPolyLp (2 * (k + 1) - 1 - 1) h0) ∈ subspaceN0 := by
        rw [show 2 * (k + 1) - 1 - 1 = 2 * k by omega]; exact hmem k
      exact subspaceN0.smul_mem _ (subspaceN0.sub_mem (subspaceN0.smul_mem _ h3m)
        (subspaceN0.smul_mem _ h4m))
  have hle : subspaceN0 ≤ numberOp.domain := by
    rw [← map_subspaceM0_eq_subspaceN0]
    rintro _ ⟨f, hf, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact numberOp.domain.add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact numberOp.domain.smul_mem c hx) hf
    rintro _ ⟨n, α, h0, h1, rfl⟩
    exact (hgen n h0 h1).1
  refine ⟨hle, fun φ hφ ↦ ?_⟩
  have hM0 : wienerItoU.symm φ ∈ subspaceM0 := symm_mem_subspaceM0 hφ
  suffices h : ∀ g (hg : g ∈ subspaceM0),
      numberOp ⟨wienerItoU g, hle
        (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hg)⟩ ∈ subspaceN0 by
    have := h (wienerItoU.symm φ) hM0
    simpa only [wienerItoU.apply_symm_apply] using this
  intro g hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨n, α, h0, h1, rfl⟩
    exact (hgen n h0 h1).2
  · have hz : (⟨wienerItoU 0, hle
        (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem subspaceM0.zero_mem)⟩ :
        numberOp.domain) = 0 := Subtype.ext (map_zero wienerItoU)
    rw [hz, numberOp.map_zero]; exact subspaceN0.zero_mem
  · intro x y hx hy ihx ihy
    have hsub : (⟨wienerItoU (x + y), hle (map_subspaceM0_eq_subspaceN0 ▸
        Submodule.mem_map_of_mem (subspaceM0.add_mem hx hy))⟩ : numberOp.domain) =
        ⟨wienerItoU x, hle (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hx)⟩ +
        ⟨wienerItoU y, hle (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hy)⟩ :=
      Subtype.ext (map_add wienerItoU x y)
    rw [hsub, numberOp.map_add]; exact subspaceN0.add_mem ihx ihy
  · intro c x hx ihx
    have hsub : (⟨wienerItoU (c • x), hle (map_subspaceM0_eq_subspaceN0 ▸
        Submodule.mem_map_of_mem (subspaceM0.smul_mem c hx))⟩ : numberOp.domain) =
        c • ⟨wienerItoU x, hle (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hx)⟩ :=
      Subtype.ext (map_smul wienerItoU c x)
    rw [hsub, numberOp.map_smul]; exact subspaceN0.smul_mem c ihx

/-- `N` leaves `𝒩_1` invariant: `𝒩_1 ≤ D(N)` and `N (𝒩_1) ≤ 𝒩_1`. -/
theorem numberOp_maps_subspaceN1 :
    ∃ hN : subspaceN1 ≤ numberOp.domain,
      ∀ φ (hφ : φ ∈ subspaceN1), numberOp ⟨φ, hN hφ⟩ ∈ subspaceN1 := by
  have hgen : ∀ (n : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1),
      ∃ hN : wienerItoU (gaussPolyLp (2 * n + 1) h0) ∈ numberOp.domain,
        numberOp ⟨wienerItoU (gaussPolyLp (2 * n + 1) h0), hN⟩ ∈ subspaceN1 := by
    intro n α h0 h1
    have ha := annihOp_wienerItoU_gaussPolyLp (2 * n + 1) h0
    have hcdom : annihOp ⟨wienerItoU (gaussPolyLp (2 * n + 1) h0),
        wienerItoU_gaussPolyLp_mem_annihOp_domain (2 * n + 1) h0⟩ ∈ creatOp.domain := by
      rw [ha]
      exact creatOp.domain.add_mem
        (creatOp.domain.smul_mem _ (wienerItoU_gaussPolyLp_mem_creatOp_domain _ h0))
        (creatOp.domain.smul_mem _ (wienerItoU_gaussPolyLp_mem_creatOp_domain _ h0))
    obtain ⟨hN, hNeq⟩ := numberOp_eq_creatOp_annihOp
      (wienerItoU_gaussPolyLp_mem_annihOp_domain (2 * n + 1) h0) hcdom
    refine ⟨hN, ?_⟩
    rw [hNeq]
    have hsub : (⟨annihOp ⟨wienerItoU (gaussPolyLp (2 * n + 1) h0),
        wienerItoU_gaussPolyLp_mem_annihOp_domain (2 * n + 1) h0⟩, hcdom⟩ : creatOp.domain) =
        (((1 - α) / Real.sqrt 2 : ℝ) : ℂ) •
          ⟨wienerItoU (gaussPolyLp (2 * n + 1 + 1) h0),
            wienerItoU_gaussPolyLp_mem_creatOp_domain _ h0⟩ +
        ((((2 * n + 1 : ℕ) : ℝ) / Real.sqrt 2 : ℝ) : ℂ) •
          ⟨wienerItoU (gaussPolyLp (2 * n + 1 - 1) h0),
            wienerItoU_gaussPolyLp_mem_creatOp_domain _ h0⟩ := Subtype.ext ha
    rw [hsub, creatOp.map_add, creatOp.map_smul, creatOp.map_smul,
      creatOp_wienerItoU_gaussPolyLp (2 * n + 1 + 1) h0,
      creatOp_wienerItoU_gaussPolyLp (2 * n + 1 - 1) h0]
    have hmem : ∀ j : ℕ, wienerItoU (gaussPolyLp (2 * j + 1) h0) ∈ subspaceN1 := fun j ↦ by
      rw [← map_subspaceM1_eq_subspaceN1]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, α, h0, h1, rfl⟩)
    have h1m : wienerItoU (gaussPolyLp (2 * n + 1 + 1 + 1) h0) ∈ subspaceN1 := by
      rw [show 2 * n + 1 + 1 + 1 = 2 * (n + 1) + 1 by omega]; exact hmem (n + 1)
    have h2m : wienerItoU (gaussPolyLp (2 * n + 1 + 1 - 1) h0) ∈ subspaceN1 := by
      rw [Nat.add_sub_cancel]; exact hmem n
    have h3m : wienerItoU (gaussPolyLp (2 * n + 1 - 1 + 1) h0) ∈ subspaceN1 := by
      rw [Nat.add_sub_cancel]; exact hmem n
    refine subspaceN1.add_mem
      (subspaceN1.smul_mem _ (subspaceN1.sub_mem (subspaceN1.smul_mem _ h1m)
        (subspaceN1.smul_mem _ h2m))) ?_
    cases n with
    | zero =>
      simp only [Nat.mul_zero, zero_add, Nat.sub_self, Nat.cast_zero, zero_div,
        Complex.ofReal_zero, zero_smul, sub_zero]
      exact subspaceN1.smul_mem _ (subspaceN1.smul_mem _ h3m)
    | succ k =>
      have h4m : wienerItoU (gaussPolyLp (2 * (k + 1) + 1 - 1 - 1) h0) ∈ subspaceN1 := by
        rw [show 2 * (k + 1) + 1 - 1 - 1 = 2 * k + 1 by omega]; exact hmem k
      exact subspaceN1.smul_mem _ (subspaceN1.sub_mem (subspaceN1.smul_mem _ h3m)
        (subspaceN1.smul_mem _ h4m))
  have hle : subspaceN1 ≤ numberOp.domain := by
    rw [← map_subspaceM1_eq_subspaceN1]
    rintro _ ⟨f, hf, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact numberOp.domain.add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact numberOp.domain.smul_mem c hx) hf
    rintro _ ⟨n, α, h0, h1, rfl⟩
    exact (hgen n h0 h1).1
  refine ⟨hle, fun φ hφ ↦ ?_⟩
  have hM1 : wienerItoU.symm φ ∈ subspaceM1 := symm_mem_subspaceM1 hφ
  suffices h : ∀ g (hg : g ∈ subspaceM1),
      numberOp ⟨wienerItoU g, hle
        (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hg)⟩ ∈ subspaceN1 by
    have := h (wienerItoU.symm φ) hM1
    simpa only [wienerItoU.apply_symm_apply] using this
  intro g hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨n, α, h0, h1, rfl⟩
    exact (hgen n h0 h1).2
  · have hz : (⟨wienerItoU 0, hle
        (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem subspaceM1.zero_mem)⟩ :
        numberOp.domain) = 0 := Subtype.ext (map_zero wienerItoU)
    rw [hz, numberOp.map_zero]; exact subspaceN1.zero_mem
  · intro x y hx hy ihx ihy
    have hsub : (⟨wienerItoU (x + y), hle (map_subspaceM1_eq_subspaceN1 ▸
        Submodule.mem_map_of_mem (subspaceM1.add_mem hx hy))⟩ : numberOp.domain) =
        ⟨wienerItoU x, hle (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hx)⟩ +
        ⟨wienerItoU y, hle (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hy)⟩ :=
      Subtype.ext (map_add wienerItoU x y)
    rw [hsub, numberOp.map_add]; exact subspaceN1.add_mem ihx ihy
  · intro c x hx ihx
    have hsub : (⟨wienerItoU (c • x), hle (map_subspaceM1_eq_subspaceN1 ▸
        Submodule.mem_map_of_mem (subspaceM1.smul_mem c hx))⟩ : numberOp.domain) =
        c • ⟨wienerItoU x, hle (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hx)⟩ :=
      Subtype.ext (map_smul wienerItoU c x)
    rw [hsub, numberOp.map_smul]; exact subspaceN1.smul_mem c ihx

/-- Canonical commutation relation `[N, S_0] = -i 1` on `𝒩_0` (Section 4.1). -/
theorem opComm_numberOp_opS0_on_N0 {φ : ell2} (hφ : φ ∈ subspaceN0) :
    ∃ hcomm : φ ∈ (opComm numberOp opS0).domain,
      opComm numberOp opS0 ⟨φ, hcomm⟩ = (-Complex.I) • φ := by
  obtain ⟨hN_le, hN_maps⟩ := numberOp_maps_subspaceN0
  have hφN : φ ∈ numberOp.domain := hN_le hφ
  have hNφ_N0 : numberOp ⟨φ, hφN⟩ ∈ subspaceN0 := hN_maps φ hφ
  obtain ⟨hcommL, hL_eq⟩ := opComm_numberOp_opLog_of_shift
    shiftB0CLM_comm_numberOp.1 shiftB0CLM_comm_numberOp.2 hφN
    (subspaceN0_le_opLA0_domain hφ) (subspaceN0_le_opLA0_domain hNφ_N0)
    (tendsto_oneSub_shiftB0CLM_pow_zero_on_N0 hφ)
  have hS0_eq : opS0 ⟨φ, subspaceN0_le_opS0_domain hφ⟩ =
      (Complex.I / 2) • opLog (shiftB0CLM.toLinearMap.toPMap ⊤)
        ⟨φ, subspaceN0_le_opLA0_domain hφ⟩ := opS0_eq_opLA0_on_N0 hφ
  have hS0N_eq : opS0 ⟨numberOp ⟨φ, hφN⟩, subspaceN0_le_opS0_domain hNφ_N0⟩ =
      (Complex.I / 2) • opLog (shiftB0CLM.toLinearMap.toPMap ⊤)
        ⟨numberOp ⟨φ, hφN⟩, subspaceN0_le_opLA0_domain hNφ_N0⟩ := opS0_eq_opLA0_on_N0 hNφ_N0
  have hS0_memN : opS0 ⟨φ, subspaceN0_le_opS0_domain hφ⟩ ∈ numberOp.domain := by
    rw [hS0_eq]
    exact numberOp.domain.smul_mem _ (mem_opComm_domain_iff.mp hcommL).1.2
  have hcomm : φ ∈ (opComm numberOp opS0).domain := by
    rw [mem_opComm_domain_iff]
    exact ⟨⟨subspaceN0_le_opS0_domain hφ, hS0_memN⟩, ⟨hφN, subspaceN0_le_opS0_domain hNφ_N0⟩⟩
  refine ⟨hcomm, ?_⟩
  rw [opComm_apply (subspaceN0_le_opS0_domain hφ) hS0_memN hφN (subspaceN0_le_opS0_domain hNφ_N0)]
  have hsub1 : (⟨opS0 ⟨φ, subspaceN0_le_opS0_domain hφ⟩, hS0_memN⟩ : numberOp.domain) =
      (Complex.I / 2) • ⟨opLog (shiftB0CLM.toLinearMap.toPMap ⊤)
        ⟨φ, (mem_opComm_domain_iff.mp hcommL).1.1⟩, (mem_opComm_domain_iff.mp hcommL).1.2⟩ :=
    Subtype.ext hS0_eq
  rw [hsub1, numberOp.map_smul, hS0N_eq, ← smul_sub]
  have hdiff : numberOp ⟨opLog (shiftB0CLM.toLinearMap.toPMap ⊤)
      ⟨φ, (mem_opComm_domain_iff.mp hcommL).1.1⟩, (mem_opComm_domain_iff.mp hcommL).1.2⟩ -
      opLog (shiftB0CLM.toLinearMap.toPMap ⊤)
        ⟨numberOp ⟨φ, hφN⟩, subspaceN0_le_opLA0_domain hNφ_N0⟩ = (-((2 : ℕ) : ℂ)) • φ := by
    rw [opComm_apply (mem_opComm_domain_iff.mp hcommL).1.1 (mem_opComm_domain_iff.mp hcommL).1.2
      (mem_opComm_domain_iff.mp hcommL).2.1 (mem_opComm_domain_iff.mp hcommL).2.2] at hL_eq
    exact hL_eq
  rw [hdiff, smul_smul]
  congr 1; push_cast; ring

/-- Canonical commutation relation `[N, S_1] = -i 1` on `𝒩_1` (Section 4.1). -/
theorem opComm_numberOp_opS1_on_N1 {φ : ell2} (hφ : φ ∈ subspaceN1) :
    ∃ hcomm : φ ∈ (opComm numberOp opS1).domain,
      opComm numberOp opS1 ⟨φ, hcomm⟩ = (-Complex.I) • φ := by
  obtain ⟨hN_le, hN_maps⟩ := numberOp_maps_subspaceN1
  have hφN : φ ∈ numberOp.domain := hN_le hφ
  have hNφ_N1 : numberOp ⟨φ, hφN⟩ ∈ subspaceN1 := hN_maps φ hφ
  obtain ⟨hcommL, hL_eq⟩ := opComm_numberOp_opLog_of_shift
    shiftB1CLM_comm_numberOp.1 shiftB1CLM_comm_numberOp.2 hφN
    (subspaceN1_le_opLA1_domain hφ) (subspaceN1_le_opLA1_domain hNφ_N1)
    (tendsto_oneSub_shiftB1CLM_pow_zero_on_N1 hφ)
  have hS1_eq : opS1 ⟨φ, subspaceN1_le_opS1_domain hφ⟩ =
      (Complex.I / 2) • opLog (shiftB1CLM.toLinearMap.toPMap ⊤)
        ⟨φ, subspaceN1_le_opLA1_domain hφ⟩ := opS1_eq_opLA1_on_N1 hφ
  have hS1N_eq : opS1 ⟨numberOp ⟨φ, hφN⟩, subspaceN1_le_opS1_domain hNφ_N1⟩ =
      (Complex.I / 2) • opLog (shiftB1CLM.toLinearMap.toPMap ⊤)
        ⟨numberOp ⟨φ, hφN⟩, subspaceN1_le_opLA1_domain hNφ_N1⟩ := opS1_eq_opLA1_on_N1 hNφ_N1
  have hS1_memN : opS1 ⟨φ, subspaceN1_le_opS1_domain hφ⟩ ∈ numberOp.domain := by
    rw [hS1_eq]
    exact numberOp.domain.smul_mem _ (mem_opComm_domain_iff.mp hcommL).1.2
  have hcomm : φ ∈ (opComm numberOp opS1).domain := by
    rw [mem_opComm_domain_iff]
    exact ⟨⟨subspaceN1_le_opS1_domain hφ, hS1_memN⟩, ⟨hφN, subspaceN1_le_opS1_domain hNφ_N1⟩⟩
  refine ⟨hcomm, ?_⟩
  rw [opComm_apply (subspaceN1_le_opS1_domain hφ) hS1_memN hφN (subspaceN1_le_opS1_domain hNφ_N1)]
  have hsub1 : (⟨opS1 ⟨φ, subspaceN1_le_opS1_domain hφ⟩, hS1_memN⟩ : numberOp.domain) =
      (Complex.I / 2) • ⟨opLog (shiftB1CLM.toLinearMap.toPMap ⊤)
        ⟨φ, (mem_opComm_domain_iff.mp hcommL).1.1⟩, (mem_opComm_domain_iff.mp hcommL).1.2⟩ :=
    Subtype.ext hS1_eq
  rw [hsub1, numberOp.map_smul, hS1N_eq, ← smul_sub]
  have hdiff : numberOp ⟨opLog (shiftB1CLM.toLinearMap.toPMap ⊤)
      ⟨φ, (mem_opComm_domain_iff.mp hcommL).1.1⟩, (mem_opComm_domain_iff.mp hcommL).1.2⟩ -
      opLog (shiftB1CLM.toLinearMap.toPMap ⊤)
        ⟨numberOp ⟨φ, hφN⟩, subspaceN1_le_opLA1_domain hNφ_N1⟩ = (-((2 : ℕ) : ℂ)) • φ := by
    rw [opComm_apply (mem_opComm_domain_iff.mp hcommL).1.1 (mem_opComm_domain_iff.mp hcommL).1.2
      (mem_opComm_domain_iff.mp hcommL).2.1 (mem_opComm_domain_iff.mp hcommL).2.2] at hL_eq
    exact hL_eq
  rw [hdiff, smul_smul]
  congr 1; push_cast; ring

private lemma wienerItoU_numberOpL2_apply {g : L2R} (hg : g ∈ numberOpL2.domain) :
    wienerItoU (numberOpL2 ⟨g, hg⟩) =
      numberOp ⟨wienerItoU g, LinearPMap.mem_unitaryConj_domain_iff.mp hg⟩ := by
  have h := congrArg wienerItoU (LinearPMap.unitaryConj_apply wienerItoU.symm numberOp ⟨g, hg⟩)
  rw [wienerItoU.apply_symm_apply] at h
  exact h

/-- Canonical commutation relation `[N_L2, h_0] = -i 1` on `ℳ_0` (`h_0 = -arctan(q⁻¹ p)`). -/
theorem opComm_numberOpL2_opH0_on_M0 {f : L2R} (hf : f ∈ subspaceM0) :
    ∃ hcomm : f ∈ (opComm numberOpL2 opH0).domain,
      opComm numberOpL2 opH0 ⟨f, hcomm⟩ = (-Complex.I) • f := by
  have hN0 : wienerItoU f ∈ subspaceN0 :=
    map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hf
  obtain ⟨hcommS, hSeq⟩ := opComm_numberOp_opS0_on_N0 hN0
  obtain ⟨hH0_f, hS0_f, heq_f⟩ := wienerItoU_opH0_eq_opS0 hN0
  have hf_dom : f ∈ opH0.domain := by simpa using hH0_f
  have hUf_eq : wienerItoU (opH0 ⟨f, hf_dom⟩) = opS0 ⟨wienerItoU f, hS0_f⟩ := by
    have hsub : (⟨wienerItoU.symm (wienerItoU f), hH0_f⟩ : opH0.domain) = ⟨f, hf_dom⟩ :=
      Subtype.ext (wienerItoU.symm_apply_apply f)
    rwa [hsub] at heq_f
  have h1dom : opH0 ⟨f, hf_dom⟩ ∈ numberOpL2.domain := by
    rw [numberOpL2_def, LinearPMap.mem_unitaryConj_domain_iff]
    change wienerItoU (opH0 ⟨f, hf_dom⟩) ∈ numberOp.domain
    rw [hUf_eq]
    exact (mem_opComm_domain_iff.mp hcommS).1.2
  have hf_N : f ∈ numberOpL2.domain := by
    rw [numberOpL2_def, LinearPMap.mem_unitaryConj_domain_iff]
    exact (mem_opComm_domain_iff.mp hcommS).2.1
  have hNf_M0 : numberOpL2 ⟨f, hf_N⟩ ∈ subspaceM0 := by
    obtain ⟨hNle, hNmaps⟩ := numberOp_maps_subspaceN0
    have hUNf : wienerItoU (numberOpL2 ⟨f, hf_N⟩) = numberOp ⟨wienerItoU f, hNle hN0⟩ :=
      wienerItoU_numberOpL2_apply hf_N
    have hmemN0 : wienerItoU (numberOpL2 ⟨f, hf_N⟩) ∈ subspaceN0 := by
      rw [hUNf]; exact hNmaps _ hN0
    rw [← map_subspaceM0_eq_subspaceN0] at hmemN0
    rcases hmemN0 with ⟨g, hg, hgeq⟩
    change wienerItoU g = wienerItoU (numberOpL2 ⟨f, hf_N⟩) at hgeq
    rwa [← wienerItoU.injective hgeq]
  have hNf_dom : numberOpL2 ⟨f, hf_N⟩ ∈ opH0.domain :=
    subspaceM0_le_opArctan_qInvP_domain hNf_M0
  have hcomm : f ∈ (opComm numberOpL2 opH0).domain := by
    rw [mem_opComm_domain_iff]
    exact ⟨⟨hf_dom, h1dom⟩, ⟨hf_N, hNf_dom⟩⟩
  refine ⟨hcomm, ?_⟩
  apply wienerItoU.injective
  rw [opComm_apply hf_dom h1dom hf_N hNf_dom, map_sub, map_smul]
  have hL1 : wienerItoU (numberOpL2 ⟨opH0 ⟨f, hf_dom⟩, h1dom⟩) =
      numberOp ⟨opS0 ⟨wienerItoU f, hS0_f⟩, (mem_opComm_domain_iff.mp hcommS).1.2⟩ := by
    rw [wienerItoU_numberOpL2_apply h1dom]
    congr 1; exact Subtype.ext hUf_eq
  have hUNf : wienerItoU (numberOpL2 ⟨f, hf_N⟩) =
      numberOp ⟨wienerItoU f, (mem_opComm_domain_iff.mp hcommS).2.1⟩ :=
    wienerItoU_numberOpL2_apply hf_N
  obtain ⟨hH0_Nf, hS0_Nf, heq_Nf⟩ :=
    wienerItoU_opH0_eq_opS0 (map_subspaceM0_eq_subspaceN0 ▸ Submodule.mem_map_of_mem hNf_M0)
  have hL2 : wienerItoU (opH0 ⟨numberOpL2 ⟨f, hf_N⟩, hNf_dom⟩) =
      opS0 ⟨numberOp ⟨wienerItoU f, (mem_opComm_domain_iff.mp hcommS).2.1⟩,
        (mem_opComm_domain_iff.mp hcommS).2.2⟩ := by
    change wienerItoU (opH0 ⟨wienerItoU.symm (wienerItoU (numberOpL2 ⟨f, hf_N⟩)), hH0_Nf⟩) =
      opS0 ⟨wienerItoU (numberOpL2 ⟨f, hf_N⟩), hS0_Nf⟩ at heq_Nf
    have hsub1 : (⟨wienerItoU.symm (wienerItoU (numberOpL2 ⟨f, hf_N⟩)), hH0_Nf⟩ : opH0.domain) =
        ⟨numberOpL2 ⟨f, hf_N⟩, hNf_dom⟩ := Subtype.ext (wienerItoU.symm_apply_apply _)
    rw [hsub1] at heq_Nf
    rw [heq_Nf]; congr 1; exact Subtype.ext hUNf
  rw [hL1, hL2]
  rw [opComm_apply (mem_opComm_domain_iff.mp hcommS).1.1 (mem_opComm_domain_iff.mp hcommS).1.2
    (mem_opComm_domain_iff.mp hcommS).2.1 (mem_opComm_domain_iff.mp hcommS).2.2] at hSeq
  exact hSeq

/-- Canonical commutation relation `[N_L2, h_1] = -i 1` on `ℳ_1` (`h_1 = -arctan(p q⁻¹)`). -/
theorem opComm_numberOpL2_opH1_on_M1 {f : L2R} (hf : f ∈ subspaceM1) :
    ∃ hcomm : f ∈ (opComm numberOpL2 opH1).domain,
      opComm numberOpL2 opH1 ⟨f, hcomm⟩ = (-Complex.I) • f := by
  have hN1 : wienerItoU f ∈ subspaceN1 :=
    map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hf
  obtain ⟨hcommS, hSeq⟩ := opComm_numberOp_opS1_on_N1 hN1
  obtain ⟨hH1_f, hS1_f, heq_f⟩ := wienerItoU_opH1_eq_opS1 hN1
  have hf_dom : f ∈ opH1.domain := by simpa using hH1_f
  have hUf_eq : wienerItoU (opH1 ⟨f, hf_dom⟩) = opS1 ⟨wienerItoU f, hS1_f⟩ := by
    have hsub : (⟨wienerItoU.symm (wienerItoU f), hH1_f⟩ : opH1.domain) = ⟨f, hf_dom⟩ :=
      Subtype.ext (wienerItoU.symm_apply_apply f)
    rwa [hsub] at heq_f
  have h1dom : opH1 ⟨f, hf_dom⟩ ∈ numberOpL2.domain := by
    rw [numberOpL2_def, LinearPMap.mem_unitaryConj_domain_iff]
    change wienerItoU (opH1 ⟨f, hf_dom⟩) ∈ numberOp.domain
    rw [hUf_eq]
    exact (mem_opComm_domain_iff.mp hcommS).1.2
  have hf_N : f ∈ numberOpL2.domain := by
    rw [numberOpL2_def, LinearPMap.mem_unitaryConj_domain_iff]
    exact (mem_opComm_domain_iff.mp hcommS).2.1
  have hNf_M1 : numberOpL2 ⟨f, hf_N⟩ ∈ subspaceM1 := by
    obtain ⟨hNle, hNmaps⟩ := numberOp_maps_subspaceN1
    have hUNf : wienerItoU (numberOpL2 ⟨f, hf_N⟩) = numberOp ⟨wienerItoU f, hNle hN1⟩ :=
      wienerItoU_numberOpL2_apply hf_N
    have hmemN1 : wienerItoU (numberOpL2 ⟨f, hf_N⟩) ∈ subspaceN1 := by
      rw [hUNf]; exact hNmaps _ hN1
    rw [← map_subspaceM1_eq_subspaceN1] at hmemN1
    rcases hmemN1 with ⟨g, hg, hgeq⟩
    change wienerItoU g = wienerItoU (numberOpL2 ⟨f, hf_N⟩) at hgeq
    rwa [← wienerItoU.injective hgeq]
  have hNf_dom : numberOpL2 ⟨f, hf_N⟩ ∈ opH1.domain :=
    subspaceM1_le_opArctan_pQInv_domain hNf_M1
  have hcomm : f ∈ (opComm numberOpL2 opH1).domain := by
    rw [mem_opComm_domain_iff]
    exact ⟨⟨hf_dom, h1dom⟩, ⟨hf_N, hNf_dom⟩⟩
  refine ⟨hcomm, ?_⟩
  apply wienerItoU.injective
  rw [opComm_apply hf_dom h1dom hf_N hNf_dom, map_sub, map_smul]
  have hL1 : wienerItoU (numberOpL2 ⟨opH1 ⟨f, hf_dom⟩, h1dom⟩) =
      numberOp ⟨opS1 ⟨wienerItoU f, hS1_f⟩, (mem_opComm_domain_iff.mp hcommS).1.2⟩ := by
    rw [wienerItoU_numberOpL2_apply h1dom]
    congr 1; exact Subtype.ext hUf_eq
  have hUNf : wienerItoU (numberOpL2 ⟨f, hf_N⟩) =
      numberOp ⟨wienerItoU f, (mem_opComm_domain_iff.mp hcommS).2.1⟩ :=
    wienerItoU_numberOpL2_apply hf_N
  obtain ⟨hH1_Nf, hS1_Nf, heq_Nf⟩ :=
    wienerItoU_opH1_eq_opS1 (map_subspaceM1_eq_subspaceN1 ▸ Submodule.mem_map_of_mem hNf_M1)
  have hL2 : wienerItoU (opH1 ⟨numberOpL2 ⟨f, hf_N⟩, hNf_dom⟩) =
      opS1 ⟨numberOp ⟨wienerItoU f, (mem_opComm_domain_iff.mp hcommS).2.1⟩,
        (mem_opComm_domain_iff.mp hcommS).2.2⟩ := by
    change wienerItoU (opH1 ⟨wienerItoU.symm (wienerItoU (numberOpL2 ⟨f, hf_N⟩)), hH1_Nf⟩) =
      opS1 ⟨wienerItoU (numberOpL2 ⟨f, hf_N⟩), hS1_Nf⟩ at heq_Nf
    have hsub1 : (⟨wienerItoU.symm (wienerItoU (numberOpL2 ⟨f, hf_N⟩)), hH1_Nf⟩ : opH1.domain) =
        ⟨numberOpL2 ⟨f, hf_N⟩, hNf_dom⟩ := Subtype.ext (wienerItoU.symm_apply_apply _)
    rw [hsub1] at heq_Nf
    rw [heq_Nf]; congr 1; exact Subtype.ext hUNf
  rw [hL1, hL2]
  rw [opComm_apply (mem_opComm_domain_iff.mp hcommS).1.1 (mem_opComm_domain_iff.mp hcommS).1.2
    (mem_opComm_domain_iff.mp hcommS).2.1 (mem_opComm_domain_iff.mp hcommS).2.2] at hSeq
  exact hSeq

theorem subspaceN0_ne_bot : subspaceN0 ≠ ⊥ := by
  intro hbot
  have hβ := norm_ofReal_lt_one_of_mem_Ioo (β := 1 / 2) (by norm_num) (by norm_num)
  have hmem : superCoherentVec ((1 / 2 : ℝ) : ℂ) hβ ∈ subspaceN0 :=
    subspaceS0_le_subspaceN0 (Submodule.subset_span ⟨1 / 2, by norm_num, by norm_num, rfl⟩)
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 := congrArg (fun f : ell2 ↦ f 0) hmem
  have hv0 : superCoherentVec ((1 / 2 : ℝ) : ℂ) hβ 0 = 1 := by
    simpa using superCoherentVec_apply_even ((1 / 2 : ℝ) : ℂ) hβ 0
  rw [hv0] at h0; exact one_ne_zero h0

theorem subspaceN1_ne_bot : subspaceN1 ≠ ⊥ := by
  intro hbot
  have hβ := norm_ofReal_lt_one_of_mem_Ioo (β := 1 / 2) (by norm_num) (by norm_num)
  have hdom := superCoherent_mem_creatOp_pow_domain ((1 / 2 : ℝ) : ℂ) hβ 1
  rw [LinearPMap.pow_domain, LinearPMap.domainPow_one] at hdom
  have hmem : creatOp ⟨superCoherentVec ((1 / 2 : ℝ) : ℂ) hβ, hdom⟩ ∈ subspaceN1 :=
    subspaceS1_le_subspaceN1 (Submodule.subset_span ⟨1 / 2, by norm_num, by norm_num, rfl⟩)
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 := congrArg (fun f : ell2 ↦ f 1) hmem
  rw [creatOp_apply_succ] at h1
  have hv0 : superCoherentVec ((1 / 2 : ℝ) : ℂ) hβ 0 = 1 := by
    simpa using superCoherentVec_apply_even ((1 / 2 : ℝ) : ℂ) hβ 0
  rw [hv0, mul_one] at h1
  norm_num at h1

theorem isCCRDomain_numberOp_opS0_N0 : IsCCRDomain numberOp opS0 subspaceN0 :=
  ⟨subspaceN0_ne_bot, fun _ hφ ↦ (opComm_numberOp_opS0_on_N0 hφ).1,
    fun φ ↦ (opComm_numberOp_opS0_on_N0 φ.2).2⟩

theorem isCCRDomain_numberOp_opS1_N1 : IsCCRDomain numberOp opS1 subspaceN1 :=
  ⟨subspaceN1_ne_bot, fun _ hφ ↦ (opComm_numberOp_opS1_on_N1 hφ).1,
    fun φ ↦ (opComm_numberOp_opS1_on_N1 φ.2).2⟩

theorem isConjugateOperator_numberOp_opS0 : IsConjugateOperator numberOp opS0 :=
  ⟨isSelfAdjoint_numberOp, subspaceN0, isCCRDomain_numberOp_opS0_N0⟩

theorem isConjugateOperator_numberOp_opS1 : IsConjugateOperator numberOp opS1 :=
  ⟨isSelfAdjoint_numberOp, subspaceN1, isCCRDomain_numberOp_opS1_N1⟩

end TelescopingCommutator

end Papers.arxiv_2404_12286

end
