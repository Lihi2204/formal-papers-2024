module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.EigenweightEstimates

/-!
# Theorem 1.1 Cases (b)–(e) and Case (f) Structural Helpers

Section 2.4 (`\label{subsection proof}`, `main2.tex` lines 452–495) and Section 1.2
(`\label{Thm big ex spex}`, `main2.tex` lines 110–125) of Byrne, Desai, and Tait,
*A general theorem in spectral extremal graph theory* (`arXiv:2401.07266`, `main2.tex`):

1. **Case (e) (`spexFamily_case_e`)**: join decomposition `K_k + Y` with `e(Y) ≥ e(X) - O(n^{1/2})`
   and bounded `Δ(Y)`.
2. **Case (b) (`spexFamily_case_b`)**: `SPEX(n, ℱ) = {K_k + \overline{K_{n - k}}}` up to
   isomorphism.
3. **Case (c) (`spexFamily_case_c`)**: `SPEX(n, ℱ) = {K_k + (K₂ ∪ \overline{K_{n - k - 2}})}` up
   to isomorphism.
4. **Case (d) (`spexFamily_case_d`)**: `SPEX(n, ℱ) ⊆ EX^{K_k + \overline{K_{n - k}}}(n, ℱ)` when
   `Q < 3 / 4` and `ℱ` is finite.
5. **Case (f) helpers**: disjoint high-degree star extraction, degree-deficit count bounds, and
   good-vertex second-order eigenweight estimates.

## Main declarations

- `Papers.«arxiv-2401.07266».spexFamily_case_b`
- `Papers.«arxiv-2401.07266».spexFamily_case_c`
- `Papers.«arxiv-2401.07266».spexFamily_case_d`
- `Papers.«arxiv-2401.07266».spexFamily_case_e`
- `Papers.«arxiv-2401.07266».mem_EXContains_join_bot_of_iso_join_card_eq`
- `Papers.«arxiv-2401.07266».card_filter_deg_gt_le_of_not_familyFree_stars`
- `Papers.«arxiv-2401.07266».good_vertex_eigenweight_bounds`

## Source correspondence

Corresponds to `main2.tex`, Theorem 1.1 (`\label{Thm big ex spex}`,
lines 110–125 and lines 452–495).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. General `O(√n)` Edge-Deficit Bound and Theorem 1.1 Case (e) -/

private lemma card_edgeFinset_sub_le_sqrt_general {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k)
    (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hcase : CommonCaseSetup ℱ k) (X : ∀ n : ℕ, SimpleGraph (Fin (n - k)))
    (hEX : ∀ᶠ n : ℕ in Filter.atTop,
      IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (X n)))
    {Q C₀ : ℝ} (hQ_nn : 0 ≤ Q)
    (hQC : ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀) :
    ∃ (C_e : ℝ) (M_deg : ℕ), 0 ≤ C_e ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ G ∈ SPEXFamily n ℱ,
        ∃ Y : SimpleGraph (Fin (n - k)),
          Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join Y) ∧
          (by classical exact ((X n).edgeFinset.card : ℝ) - C_e * Real.sqrt (n : ℝ) ≤
            (Y.edgeFinset.card : ℝ)) ∧
          (by classical exact Y.maxDegree) ≤ M_deg := by
  classical
  obtain ⟨M_deg, hM_deg⟩ :=
    eventually_spexFamily_iso_join_top hk hex hnot_bip hcase X hEX ⟨Q, C₀, hQC⟩
  let C_e : ℝ := 6 * (M_deg : ℝ) * (Q + max 0 C₀ + 1) * Real.sqrt 2
  refine ⟨C_e, M_deg, by positivity, ?_⟩
  let N_thr : ℕ := max (2 * k + 1) (2 * (k + 2 * M_deg + 1) ^ 2)
  filter_upwards [hM_deg, hEX, hQC, Filter.eventually_ge_atTop N_thr] with
    n hn_iso hn_EX hn_QC hn_ge G hG
  have h2k1 : 2 * k + 1 ≤ n := (le_max_left _ _).trans hn_ge
  have hsq_n : 2 * (k + 2 * M_deg + 1) ^ 2 ≤ n := (le_max_right _ _).trans hn_ge
  have hkn : k ≤ n := by omega
  obtain ⟨Y, ⟨eGY⟩, hY_deg⟩ := hn_iso G hG
  refine ⟨Y, ⟨eGY⟩, ?_, hY_deg⟩
  have hdeg_u : ∀ u : Fin (n - k), Y.degree u ≤ M_deg := fun u ↦
    (Y.degree_le_maxDegree u).trans hY_deg
  have hY_free : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y) :=
    (eGY.familyFree_iff).mp (mem_SPEXFamily_iff.mp hG).1
  have hcard_sum : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨_, hX_free, hEX_eq⟩ := isGraphInEXContains_iff.mp hn_EX
  rw [hcard_sum] at hEX_eq
  have hY_le_X : Y.edgeFinset.card ≤ (X n).edgeFinset.card := by
    have h1 := card_edgeFinset_le_exContains_of_fintype
      ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k Y)⟩ hY_free
    rw [hcard_sum, ← hEX_eq, card_edgeFinset_join_top_eq, card_edgeFinset_join_top_eq] at h1
    omega
  have hY_ub : (Y.edgeFinset.card : ℝ) ≤ (Q + max 0 C₀ + 1) * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hC0 : C₀ ≤ max 0 C₀ * (n : ℝ) :=
      (by linarith [le_max_right (0 : ℝ) C₀] : C₀ ≤ max 0 C₀ * 1).trans
        (mul_le_mul_of_nonneg_left hn1 (le_max_left 0 C₀))
    have h0n : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (Nat.cast_le.mpr hY_le_X).trans (by linarith)
  have hsqrt_le_r :
      Real.sqrt ((n : ℝ) / 2) ≤ ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius := by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have h2k : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
    have hsub : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by rw [Nat.cast_sub hkn]; linarith
    exact (Real.sqrt_le_sqrt
      (show (n : ℝ) / 2 ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) by nlinarith)).trans (by
      simpa [Fintype.card_fin] using adjSpectralRadius_join_top_ge_sqrt k Y)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_n2_pos : 0 < Real.sqrt ((n : ℝ) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hr_gt :
      (k : ℝ) + 2 * (M_deg : ℝ) < ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius := by
    have h1 : 2 * ((k : ℝ) + 2 * (M_deg : ℝ) + 1) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq_n
    have hle : (k : ℝ) + 2 * (M_deg : ℝ) + 1 ≤ Real.sqrt ((n : ℝ) / 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2 * (M_deg : ℝ) + 1)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  let eqvV : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_sum])
  let H_X : SimpleGraph (Fin n) := ((⊤ : SimpleGraph (Fin k)).join (X n)).comap eqvV
  have hiso_X : H_X ≃g (⊤ : SimpleGraph (Fin k)).join (X n) := Iso.comap eqvV _
  have hspec : ((⊤ : SimpleGraph (Fin k)).join (X n)).adjSpectralRadius ≤
      ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius := by
    have hle := (isGraphInSPEX_iff_forall_le.mp (isGraphInSPEX_fin_iff.mpr hG)).2
      (hiso_X.familyFree_iff.mpr hX_free)
    rwa [hiso_X.adjSpectralRadius_eq, eGY.adjSpectralRadius_eq] at hle
  have hpert := card_edgeFinset_sub_le_of_join_spectral_ge hk Y (X n) hdeg_u hr_gt hspec
  have hdiv_le : 6 * (M_deg : ℝ) * (Y.edgeFinset.card : ℝ) /
        ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius ≤
      6 * (M_deg : ℝ) * ((Q + max 0 C₀ + 1) * (n : ℝ)) / Real.sqrt ((n : ℝ) / 2) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hY_ub (by positivity))
      hsqrt_n2_pos hsqrt_le_r
  have hsqrt_id : (n : ℝ) / Real.sqrt ((n : ℝ) / 2) = Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_div hn_pos.le 2, div_div_eq_mul_div, mul_comm (n : ℝ) (Real.sqrt 2)]
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hpos_sn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    field_simp [hpos_sn.ne']; linarith
  have hrew : 6 * (M_deg : ℝ) * ((Q + max 0 C₀ + 1) * (n : ℝ)) / Real.sqrt ((n : ℝ) / 2) =
      C_e * Real.sqrt (n : ℝ) := by
    calc 6 * (M_deg : ℝ) * ((Q + max 0 C₀ + 1) * (n : ℝ)) / Real.sqrt ((n : ℝ) / 2)
        = 6 * (M_deg : ℝ) * (Q + max 0 C₀ + 1) * ((n : ℝ) / Real.sqrt ((n : ℝ) / 2)) := by ring
      _ = C_e * Real.sqrt (n : ℝ) := by rw [hsqrt_id]; dsimp only [C_e]; ring
  linarith

/-- **Theorem 1.1 Case (e) (`\label{Thm big ex spex}`, `main2.tex` line 124 & lines 452–457)**:
if `1 ≤ k`, `ex(n, ℱ) = O(n)`, `K_{k + 1, ∞}` is not `ℱ`-free, `ℱ` is finite,
`K_k + X n ∈ EX^{K_{k, n - k}}(n, ℱ)` eventually with `e(X n) ≤ Q n + C₀` for some `3 / 4 ≤ Q`,
then there exist `C_e ≥ 0` and `M_deg : ℕ` such that eventually every `G ∈ SPEXFamily n ℱ` is
isomorphic to `K_k + Y` with `e(Y) ≥ e(X n) - C_e √n` and `Y.maxDegree ≤ M_deg`. -/
theorem spexFamily_case_e {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hfin : ℱ.Finite) (X : ∀ n : ℕ, SimpleGraph (Fin (n - k)))
    (hEX : ∀ᶠ n : ℕ in Filter.atTop,
      IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (X n)))
    {Q : ℝ} (hQ : 3 / 4 ≤ Q)
    (hX_edges : ∃ C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀) :
    ∃ (C_e : ℝ) (M_deg : ℕ), 0 ≤ C_e ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ G ∈ SPEXFamily n ℱ,
        ∃ Y : SimpleGraph (Fin (n - k)),
          Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join Y) ∧
          (by classical exact ((X n).edgeFinset.card : ℝ) - C_e * Real.sqrt (n : ℝ) ≤
            (Y.edgeFinset.card : ℝ)) ∧
          (by classical exact Y.maxDegree) ≤ M_deg := by
  obtain ⟨C₀, hC₀⟩ := hX_edges
  exact card_edgeFinset_sub_le_sqrt_general hk hex hnot_bip
    (CommonCaseSetup.of_join_finite hfin X hEX) X hEX (by linarith) hC₀

/-! ### 2. Theorem 1.1 Cases (b), (c), and (d) -/

/-- **Theorem 1.1 Case (b) (`\label{Thm big ex spex}`, `main2.tex` lines 114, 120, 483–494)**:
without requiring `ℱ.Finite`, if `1 ≤ k`, `ex(n, ℱ) = O(n)`, `K_{k + 1, ∞}` is not `ℱ`-free,
and `K_k + \overline{K_{n - k}} ∈ EX^{K_{k, n - k}}(n, ℱ)` eventually, then eventually
`G ∈ SPEXFamily n ℱ ↔ Nonempty (G ≃g K_k + \overline{K_{n - k}})`. -/
theorem spexFamily_case_b {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hb : ∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXContains
      (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
      ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      G ∈ SPEXFamily n ℱ ↔
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) := by
  classical
  let X : ∀ n : ℕ, SimpleGraph (Fin (n - k)) := fun _ ↦ ⊥
  have hbot_any : ∀ (m : ℕ) {inst : Fintype (⊥ : SimpleGraph (Fin m)).edgeSet},
      (@edgeFinset _ (⊥ : SimpleGraph (Fin m)) inst).card = 0 := by
    intro m inst; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he; induction e using Sym2.ind; exact mem_edgeFinset.mp he
  obtain ⟨_, hdecomp⟩ := eventually_spexFamily_iso_join_top hk hex hnot_bip
    ((commonCaseSetup_def ℱ k).mpr (Or.inr (Or.inl hb))) X hb
    ⟨0, 0, Filter.Eventually.of_forall fun n ↦ by rw [hbot_any (n - k)]; simp⟩
  filter_upwards [hdecomp, hb, Filter.eventually_ge_atTop k] with n hn_iso hn_EX hkn G
  have hcard_sum : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨_, hH_free, hH_eq⟩ := isGraphInEXContains_iff.mp hn_EX
  rw [hcard_sum] at hH_eq
  have hspex_iso : ∀ K ∈ SPEXFamily n ℱ,
      Nonempty (K ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) := by
    intro K hK
    obtain ⟨Y, ⟨eKY⟩, _⟩ := hn_iso K hK
    have hK_free : FamilyFree ℱ K := (mem_SPEXFamily_iff.mp hK).1
    have hY_free : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y) :=
      (eKY.familyFree_iff).mp hK_free
    have hle := card_edgeFinset_le_exContains_of_fintype
      ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k Y)⟩ hY_free
    rw [hcard_sum, ← hH_eq, card_edgeFinset_join_top_eq, card_edgeFinset_join_top_eq,
      hbot_any (n - k)] at hle
    have hY_bot : Y = ⊥ := by
      ext u v; refine ⟨fun huv ↦ ?_, False.elim⟩
      have hpos := Finset.card_pos.mpr ⟨s(u, v), Y.mem_edgeFinset.mpr huv⟩; omega
    subst hY_bot; exact ⟨eKY⟩
  refine ⟨hspex_iso G, fun ⟨eGY⟩ ↦ ?_⟩
  let eqvV : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_sum])
  let H_fin : SimpleGraph (Fin n) := ((⊤ : SimpleGraph (Fin k)).join ⊥).comap eqvV
  have hiso_H : H_fin ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))) :=
    Iso.comap eqvV _
  obtain ⟨K₀, hK₀_mem⟩ := exists_mem_SPEXFamily (n := n) (ℱ := ℱ)
    ⟨H_fin, (hiso_H.familyFree_iff).mpr hH_free⟩
  obtain ⟨eK₀⟩ := hspex_iso K₀ hK₀_mem
  exact mem_SPEXFamily_of_iso hK₀_mem (eK₀.trans eGY.symm)

private lemma exists_perm_fin_send_pair_to_zero_one {m : ℕ} (hm : 2 ≤ m) {a b : Fin m}
    (hne : a ≠ b) :
    ∃ π : Fin m ≃ Fin m, (π a).val = 0 ∧ (π b).val = 1 := by
  let f0 : Fin m := ⟨0, by omega⟩; let f1 : Fin m := ⟨1, by omega⟩
  let σ₁ : Fin m ≃ Fin m := Equiv.swap a f0
  let σ₂ : Fin m ≃ Fin m := Equiv.swap (σ₁ b) f1
  let π : Fin m ≃ Fin m := σ₁.trans σ₂
  have h1 : σ₁ a = f0 := Equiv.swap_apply_left a f0
  have hne1 : σ₁ b ≠ f0 := fun h ↦ hne (σ₁.injective (h.trans h1.symm)).symm
  have hne2 : f1 ≠ f0 := fun h ↦ by have := congrArg Fin.val h; simp [f0, f1] at this
  have hπa : π a = f0 := by
    change σ₂ (σ₁ a) = f0; rw [h1]; exact Equiv.swap_apply_of_ne_of_ne hne1.symm hne2.symm
  have hπb : π b = f1 := by change σ₂ (σ₁ b) = f1; exact Equiv.swap_apply_left (σ₁ b) f1
  exact ⟨π, congrArg Fin.val hπa, congrArg Fin.val hπb⟩

/-- **Theorem 1.1 Case (c) (`\label{Thm big ex spex}`, `main2.tex` lines 115, 120, 483–494)**:
without requiring `ℱ.Finite`, if `1 ≤ k`, `ex(n, ℱ) = O(n)`, `K_{k + 1, ∞}` is not `ℱ`-free,
and `joinTopEdgeBot k (n - k) ∈ EX^{K_{k, n - k}}(n, ℱ)` eventually, then eventually
`G ∈ SPEXFamily n ℱ ↔ Nonempty (G ≃g joinTopEdgeBot k (n - k))`. -/
theorem spexFamily_case_c {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hc : ∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXContains
      (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ (joinTopEdgeBot k (n - k))) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      G ∈ SPEXFamily n ℱ ↔ Nonempty (G ≃g joinTopEdgeBot k (n - k)) := by
  classical
  let X : ∀ n : ℕ, SimpleGraph (Fin (n - k)) := fun n ↦ edgePlusBot (n - k)
  obtain ⟨_, hdecomp⟩ := eventually_spexFamily_iso_join_top hk hex hnot_bip
    ((commonCaseSetup_def ℱ k).mpr (Or.inr (Or.inr (Or.inl hc)))) X hc
    ⟨0, 1, Filter.Eventually.of_forall fun n ↦ by
      have hc1 : ∀ {inst : Fintype (X n).edgeSet}, (@edgeFinset _ (X n) inst).card ≤ 1 := by
        intro inst
        have h1 := card_edgeFinset_edgePlusBot (n - k)
        have heq : (@edgeFinset _ (X n) inst) =
            @edgeFinset _ (edgePlusBot (n - k))
              (@fintypeEdgeSet _ (edgePlusBot (n - k)) _
                (instDecidableRelEdgePlusBotAdj (n - k))) := by
          ext e; simp only [mem_edgeFinset]; rfl
        rw [heq, h1]; split_ifs <;> omega
      exact (Nat.cast_le.mpr hc1).trans (by simp)⟩
  filter_upwards [hdecomp, hc, Filter.eventually_ge_atTop (k + 2)] with n hn_iso hn_EX hn2 G
  have hkn : k ≤ n := by omega
  have hnk2 : 2 ≤ n - k := by omega
  have hcard_sum : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨_, hH_free, hH_eq⟩ := isGraphInEXContains_iff.mp hn_EX
  rw [hcard_sum] at hH_eq
  have hspex_iso : ∀ K ∈ SPEXFamily n ℱ, Nonempty (K ≃g joinTopEdgeBot k (n - k)) := by
    intro K hK
    obtain ⟨Y, ⟨eKY⟩, _⟩ := hn_iso K hK
    have hK_free : FamilyFree ℱ K := (mem_SPEXFamily_iff.mp hK).1
    have hY_free : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y) :=
      (eKY.familyFree_iff).mp hK_free
    have hY_le1 : Y.edgeFinset.card ≤ 1 := by
      have h1 := card_edgeFinset_le_exContains_of_fintype
        ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k Y)⟩ hY_free
      rw [hcard_sum, ← hH_eq, card_edgeFinset_joinTopEdgeBot, card_edgeFinset_join_top_eq] at h1
      simp only [hnk2, ↓reduceIte] at h1; omega
    have hY_pos : 1 ≤ Y.edgeFinset.card := by
      by_contra! h0
      have hY_bot : Y = ⊥ := by
        ext u v; refine ⟨fun huv ↦ ?_, False.elim⟩
        have hpos := Finset.card_pos.mpr ⟨s(u, v), Y.mem_edgeFinset.mpr huv⟩; omega
      subst hY_bot
      have hlt_graph : (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))) <
          joinTopEdgeBot k (n - k) := by
        refine lt_of_le_of_ne ?_ fun heq ↦ ?_
        · rintro (i | a) (i' | a') h <;> simp_all
        · have hadj : (joinTopEdgeBot k (n - k)).Adj (.inr ⟨0, by omega⟩) (.inr ⟨1, by omega⟩) :=
            joinTopEdgeBot_adj_inr.mpr (Or.inl ⟨rfl, rfl⟩)
          rw [← heq] at hadj; simp at hadj
      have hlt_rad :=
        (connected_join_top hk (⊥ : SimpleGraph (Fin (n - k)))).adjSpectralRadius_lt_of_lt_left
          hlt_graph
      let eqvV : Fin n ≃ Fin k ⊕ Fin (n - k) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_sum])
      let H_fin : SimpleGraph (Fin n) := (joinTopEdgeBot k (n - k)).comap eqvV
      have hiso_H : H_fin ≃g joinTopEdgeBot k (n - k) := Iso.comap eqvV _
      have hle_spex := (isGraphInSPEX_iff_forall_le.mp (isGraphInSPEX_fin_iff.mpr hK)).2
        (hiso_H.familyFree_iff.mpr hH_free)
      rw [hiso_H.adjSpectralRadius_eq, eKY.adjSpectralRadius_eq] at hle_spex
      linarith
    have hY_eq1 : Y.edgeFinset.card = 1 := le_antisymm hY_le1 hY_pos
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hY_pos
    have huniq : ∀ e' ∈ Y.edgeFinset, e' = e₀ := fun e' he' ↦
      Finset.card_le_one.mp hY_le1 e' he' e₀ he₀
    induction e₀ using Sym2.ind with | _ a b =>
    have hab : Y.Adj a b := Y.mem_edgeFinset.mp he₀
    obtain ⟨π, hπa, hπb⟩ := exists_perm_fin_send_pair_to_zero_one hnk2 (Y.ne_of_adj hab)
    let isoY : Y ≃g edgePlusBot (n - k) :=
      { toEquiv := π
        map_rel_iff' := fun {u v} ↦ by
          rw [edgePlusBot_adj]; refine ⟨?_, fun huv ↦ ?_⟩
          · rintro (⟨hu0, hv1⟩ | ⟨hu1, hv0⟩)
            · rw [π.injective (Fin.ext (hu0.trans hπa.symm)),
                π.injective (Fin.ext (hv1.trans hπb.symm))]; exact hab
            · rw [π.injective (Fin.ext (hu1.trans hπb.symm)),
                π.injective (Fin.ext (hv0.trans hπa.symm))]; exact hab.symm
          · rcases Sym2.eq_iff.mp (huniq s(u, v) (Y.mem_edgeFinset.mpr huv)) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hπa, hπb⟩
            · exact Or.inr ⟨hπb, hπa⟩ }
    let isoJ : (⊤ : SimpleGraph (Fin k)).join Y ≃g joinTopEdgeBot k (n - k) :=
      { toEquiv := Equiv.sumCongr (Equiv.refl _) isoY.toEquiv
        map_rel_iff' := by
          rintro (i | u) (i' | v)
          exacts [by simp, by simp, by simp,
            by simpa [joinTopEdgeBot_adj_inr, ← edgePlusBot_adj] using isoY.map_rel_iff] }
    exact ⟨eKY.trans isoJ⟩
  refine ⟨hspex_iso G, fun ⟨eGY⟩ ↦ ?_⟩
  let eqvV : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_sum])
  let H_fin : SimpleGraph (Fin n) := (joinTopEdgeBot k (n - k)).comap eqvV
  have hiso_H : H_fin ≃g joinTopEdgeBot k (n - k) := Iso.comap eqvV _
  obtain ⟨K₀, hK₀_mem⟩ := exists_mem_SPEXFamily (n := n) (ℱ := ℱ)
    ⟨H_fin, (hiso_H.familyFree_iff).mpr hH_free⟩
  obtain ⟨eK₀⟩ := hspex_iso K₀ hK₀_mem
  exact mem_SPEXFamily_of_iso hK₀_mem (eK₀.trans eGY.symm)

/-- If `G ≃g K_k + Y`, `K_k + X ∈ EX^{K_{k, n - k}}(n, ℱ)`, `G` is `ℱ`-free, and
`X.edgeFinset.card = Y.edgeFinset.card`, then `G ∈ EXContains n (K_k + \overline{K_{n - k}}) ℱ`.
-/
theorem mem_EXContains_join_bot_of_iso_join_card_eq {k n : ℕ} (hkn : k ≤ n)
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph (Fin n)}
    {X Y : SimpleGraph (Fin (n - k))} [DecidableRel X.Adj] [DecidableRel Y.Adj]
    (eGY : G ≃g (⊤ : SimpleGraph (Fin k)).join Y)
    (hX_EX : IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
      ((⊤ : SimpleGraph (Fin k)).join X))
    (hG_free : FamilyFree ℱ G)
    (hcard_eq : X.edgeFinset.card = Y.edgeFinset.card) :
    G ∈ EXContains n ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) ℱ := by
  classical
  have hcard_sum : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨_, _, hEX_eq⟩ := isGraphInEXContains_iff.mp hX_EX
  rw [hcard_sum] at hEX_eq
  have hjoin_bot_le_Y : (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))) ≤
      (⊤ : SimpleGraph (Fin k)).join Y := by rintro (i | a) (i' | a') h <;> simp_all
  have hsub_G : (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))) ⊑ G :=
    ⟨eGY.symm.toCopy.comp (Copy.ofLE _ _ hjoin_bot_le_Y)⟩
  have hle1 := card_edgeFinset_le_exContains (n := n) hsub_G hG_free
  obtain ⟨H₀, hH₀⟩ := exists_mem_EXContains ⟨G, hsub_G, hG_free⟩
  obtain ⟨hH₀_sub, hH₀_free, hH₀_eq⟩ := mem_EXContains_iff.mp hH₀
  have hbip_H₀ : completeBipartiteGraph (Fin k) (Fin (n - k)) ⊑ H₀ :=
    IsContained.trans ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k _)⟩ hH₀_sub
  have hle2 := card_edgeFinset_le_exContains hbip_H₀ hH₀_free
  have hG_edges : G.edgeFinset.card = ((⊤ : SimpleGraph (Fin k)).join X).edgeFinset.card := by
    rw [eGY.card_edgeFinset_eq, card_edgeFinset_join_top_eq, card_edgeFinset_join_top_eq,
      hcard_eq]
  refine mem_EXContains_iff.mpr ⟨hsub_G, hG_free, ?_⟩
  omega

/-- **Theorem 1.1 Case (d) (`\label{Thm big ex spex}`, `main2.tex` lines 116, 122, 483–492)**:
if `1 ≤ k`, `ex(n, ℱ) = O(n)`, `K_{k + 1, ∞}` is not `ℱ`-free, `ℱ` is finite, `0 ≤ Q`, `Q < 3 / 4`,
`K_k + X n ∈ EX^{K_{k, n - k}}(n, ℱ)` eventually with `e(X n) ≤ Q n + C₀`, then eventually
`SPEXFamily n ℱ ⊆ EXContains n (K_k + \overline{K_{n - k}}) ℱ`. -/
theorem spexFamily_case_d {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hfin : ℱ.Finite) {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q < 3 / 4)
    (X : ∀ n : ℕ, SimpleGraph (Fin (n - k)))
    (hEX : ∀ᶠ n : ℕ in Filter.atTop,
      IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (X n)))
    (hX_edges : ∃ C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀) :
    ∀ᶠ n : ℕ in Filter.atTop,
      SPEXFamily n ℱ ⊆
        EXContains n ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) ℱ := by
  classical
  obtain ⟨C₀, hC₀⟩ := hX_edges
  obtain ⟨C_e, M_deg, hC_e_nn, hev_sqrt⟩ := card_edgeFinset_sub_le_sqrt_general hk hex hnot_bip
    (CommonCaseSetup.of_join_finite hfin X hEX) X hEX hQ0 hC₀
  obtain ⟨ν, hν_mem, B, hev_X_edit, hY_class⟩ :=
    exists_maximalUnion_edit_of_local_opt_join.{0} hfin hQ X hEX ⟨C₀, hC₀⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hν_mem
  have hP2_e : (pathGraph 2).edgeFinset.card = 1 := by decide
  have hP3_e : (pathGraph 3).edgeFinset.card = 2 := by decide
  let K_thr : ℕ :=
    k + (6 * M_deg * max 3 (2 * B) + k + 2 * M_deg + 1) ^ 2 +
      Nat.ceil (C_e ^ 2 * 144 + 12 * (B : ℝ) + 12) + 12 * B + 24
  filter_upwards [hev_sqrt, hev_X_edit, hEX, Filter.eventually_ge_atTop K_thr] with
    n hn_sqrt hn_X hn_EX hn_ge G hG
  have hkn : k ≤ n := by omega
  have h12B : 12 * B + 12 ≤ Nat.ceil (C_e ^ 2 * 144 + 12 * (B : ℝ) + 12) := by
    have hr1 : 12 * (B : ℝ) + 12 ≤ C_e ^ 2 * 144 + 12 * (B : ℝ) + 12 := by
      linarith [show (0 : ℝ) ≤ C_e ^ 2 * 144 by positivity]
    exact_mod_cast hr1.trans (Nat.le_ceil _)
  have hn_big : 3 * k + 24 * B + 36 ≤ n := by
    have h1 : k + 1 ≤ 6 * M_deg * max 3 (2 * B) + k + 2 * M_deg + 1 := by omega
    have h2 : (k + 1) ^ 2 ≤ (6 * M_deg * max 3 (2 * B) + k + 2 * M_deg + 1) ^ 2 := by gcongr
    have h3 : 2 * k + 1 ≤ (k + 1) ^ 2 := by nlinarith
    omega
  have hnk_card_3 : (6 * M_deg * 3 + k + 2 * M_deg + 1) ^ 2 ≤ n - k :=
    (Nat.pow_le_pow_left (by gcongr; exact le_max_left 3 (2 * B)) 2).trans
      (by omega : (6 * M_deg * max 3 (2 * B) + k + 2 * M_deg + 1) ^ 2 ≤ n - k)
  have hnk_card_2B : (6 * M_deg * (2 * B) + k + 2 * M_deg + 1) ^ 2 ≤ n - k :=
    (Nat.pow_le_pow_left (by gcongr; exact le_max_right 3 (2 * B)) 2).trans
      (by omega : (6 * M_deg * max 3 (2 * B) + k + 2 * M_deg + 1) ^ 2 ≤ n - k)
  obtain ⟨Y, ⟨eGY⟩, hY_sqrt, hY_deg⟩ := hn_sqrt G hG
  obtain ⟨X', hdecX', ⟨eXX'⟩, hX'_dist⟩ := hn_X
  have hdeg_u : ∀ u : Fin (n - k), Y.degree u ≤ M_deg := fun u ↦
    (Y.degree_le_maxDegree u).trans hY_deg
  have hG_free : FamilyFree ℱ G := (mem_SPEXFamily_iff.mp hG).1
  have hY_free : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y) :=
    (eGY.familyFree_iff).mp hG_free
  obtain ⟨_, hX_free, hEX_eq⟩ := isGraphInEXContains_iff.mp hn_EX
  have hcard_sum : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  rw [hcard_sum] at hEX_eq
  have hY_le_X : Y.edgeFinset.card ≤ (X n).edgeFinset.card := by
    have h1 := card_edgeFinset_le_exContains_of_fintype
      ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k Y)⟩ hY_free
    rw [hcard_sum, ← hEX_eq, card_edgeFinset_join_top_eq, card_edgeFinset_join_top_eq] at h1
    omega
  have hY_spex : IsGraphInSPEX ℱ ((⊤ : SimpleGraph (Fin k)).join Y) := by
    rw [isGraphInSPEX_iso_iff eGY.symm]; exact isGraphInSPEX_fin_iff.mpr hG
  have hY_sat : IsFamilySaturated ℱ ((⊤ : SimpleGraph (Fin k)).join Y) :=
    isFamilySaturated_of_isGraphInSPEX hY_spex (connected_join_top hk Y)
  have hloc_opt : ∀ Z : SimpleGraph (Fin (n - k)), ∀ [DecidableRel Z.Adj],
      edgeEditDist Y Z ≤ 3 → Y.edgeFinset.card < Z.edgeFinset.card →
        ¬ FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Z) := by
    intro Z _ hdist hlt hZ_free
    have hlt_rad := adjSpectralRadius_join_lt_of_edgeEditDist_le hk Y Z hdeg_u hdist hlt
      (by simpa [Fintype.card_fin] using hnk_card_3)
    let eqvV : Fin n ≃ Fin k ⊕ Fin (n - k) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_sum])
    let H_Z : SimpleGraph (Fin n) := ((⊤ : SimpleGraph (Fin k)).join Z).comap eqvV
    have hiso_Z : H_Z ≃g (⊤ : SimpleGraph (Fin k)).join Z := Iso.comap eqvV _
    have hle_spex := (isGraphInSPEX_iff_forall_le.mp (isGraphInSPEX_fin_iff.mpr hG)).2
      (hiso_Z.familyFree_iff.mpr hZ_free)
    rw [hiso_Z.adjSpectralRadius_eq, eGY.adjSpectralRadius_eq] at hle_spex; linarith
  have hCe_sqrt_ub : C_e * Real.sqrt (n : ℝ) ≤ (n : ℝ) / 12 := by
    have hnc : Nat.ceil (C_e ^ 2 * 144 + 12 * (B : ℝ) + 12) ≤ n := by omega
    have hceil : C_e ^ 2 * 144 ≤ (n : ℝ) := by
      have h1 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ) |>.mpr hnc)
      linarith [show (0 : ℝ) ≤ 12 * (B : ℝ) + 12 by positivity]
    have hsq : (12 * (C_e * Real.sqrt (n : ℝ))) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith
    nlinarith [show 0 ≤ 12 * (C_e * Real.sqrt (n : ℝ)) by positivity]
  have hY_edit : ∃ Y' : SimpleGraph (Fin (n - k)), ∃ _ : DecidableRel Y'.Adj,
      Nonempty (Y ≃g Y') ∧ edgeEditDist Y' (maximalUnion (pathGraph ν) (n - k)) ≤ B := by
    have hc_Y := hY_class Y hY_free
    rw [Fintype.card_fin] at hc_Y
    have hsub := Nat.sub_add_cancel hkn
    rcases hν_mem with rfl | rfl | rfl
    · exact (hc_Y.1 rfl).2
    · have habs := abs_sub_card_edgeFinset_le_edgeEditDist X' (maximalUnion (pathGraph 2) (n - k))
      rw [card_edgeFinset_maximalUnion (by decide) (pathGraph 2), hP2_e, mul_one,
        ← eXX'.card_edgeFinset_eq, abs_le] at habs
      have hX_lb_r : (((n - k) / 2 : ℕ) : ℝ) - (B : ℝ) ≤ ((X n).edgeFinset.card : ℝ) :=
        sub_le_iff_le_add.mpr (by
          exact_mod_cast (by omega : (n - k) / 2 ≤ (X n).edgeFinset.card + B))
      have hnk_ge : (n : ℝ) / 3 ≤ ((n - k) / 2 : ℕ) := by
        have hdiv := Nat.div_add_mod (n - k) 2
        have hmod := Nat.mod_lt (n - k) (by decide : 0 < 2)
        have hr : (2 : ℝ) * (n : ℝ) ≤ 6 * (((n - k) / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by linarith only [hdiv, hmod, hn_big, hsub] : 2 * n ≤ 6 * ((n - k) / 2))
        linarith
      have hBn : 2 * (B : ℝ) + 1 ≤ (n : ℝ) / 12 := by
        have hr : (24 : ℝ) * (B : ℝ) + 12 ≤ (n : ℝ) := by
          exact_mod_cast (by omega : 24 * B + 12 ≤ n)
        linarith
      have hB_lt_Y : B < Y.edgeFinset.card := by
        exact_mod_cast (by linarith [hY_sqrt, hCe_sqrt_ub, hX_lb_r, hnk_ge, hBn] :
          (B : ℝ) < (Y.edgeFinset.card : ℝ))
      exact hc_Y.2.1 rfl hY_sat hB_lt_Y
    · have habs := abs_sub_card_edgeFinset_le_edgeEditDist X' (maximalUnion (pathGraph 3) (n - k))
      rw [card_edgeFinset_maximalUnion (by decide) (pathGraph 3), hP3_e, ← eXX'.card_edgeFinset_eq,
        abs_le] at habs
      have hX_lb_r : 2 * (((n - k) / 3 : ℕ) : ℝ) - (B : ℝ) ≤ ((X n).edgeFinset.card : ℝ) :=
        sub_le_iff_le_add.mpr (by
          exact_mod_cast (by omega : 2 * ((n - k) / 3) ≤ (X n).edgeFinset.card + B))
      have h4_ge : ((n - k : ℕ) : ℝ) + 3 * (B : ℝ) + (n : ℝ) / 6 ≤
          4 * (((n - k) / 3 : ℕ) : ℝ) := by
        have hdiv := Nat.div_add_mod (n - k) 3
        have hmod := Nat.mod_lt (n - k) (by decide : 0 < 3)
        have hr : (6 : ℝ) * ((n - k : ℕ) : ℝ) + 18 * (B : ℝ) + (n : ℝ) ≤
            24 * (((n - k) / 3 : ℕ) : ℝ) := by
          exact_mod_cast (by linarith only [hdiv, hmod, hn_big, hsub] :
            6 * (n - k) + 18 * B + n ≤ 24 * ((n - k) / 3))
        linarith
      have h2Y_r : ((n - k : ℕ) : ℝ) + (B : ℝ) ≤ 2 * (Y.edgeFinset.card : ℝ) := by
        linarith [hY_sqrt, hCe_sqrt_ub, hX_lb_r, h4_ge]
      exact hc_Y.2.2 rfl hloc_opt (by exact_mod_cast h2Y_r)
  obtain ⟨Y', hdecY', ⟨eYY'⟩, hY'_dist⟩ := hY_edit
  have hY_not_lt : ¬ Y.edgeFinset.card < (X n).edgeFinset.card := by
    intro hlt_edges
    obtain ⟨Y'', hdecY'', ⟨eYY''⟩, hdist_2B⟩ := exists_iso_edgeEditDist_le_add
      ⟨Y', hdecY', ⟨eYY'⟩, hY'_dist⟩ ⟨X', hdecX', ⟨eXX'⟩, hX'_dist⟩
    let _ : DecidableRel Y''.Adj := hdecY''
    have hlt_rad := adjSpectralRadius_join_lt_of_iso_edgeEditDist_le (B := 2 * B) hk Y (X n) eYY''
      (Iso.refl : X n ≃g X n) hdeg_u (by omega : edgeEditDist Y'' (X n) ≤ 2 * B) hlt_edges
      (by simpa [Fintype.card_fin] using hnk_card_2B)
    let eqvV : Fin n ≃ Fin k ⊕ Fin (n - k) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_sum])
    let H_X : SimpleGraph (Fin n) := ((⊤ : SimpleGraph (Fin k)).join (X n)).comap eqvV
    have hiso_X : H_X ≃g (⊤ : SimpleGraph (Fin k)).join (X n) := Iso.comap eqvV _
    have hle_spex := (isGraphInSPEX_iff_forall_le.mp (isGraphInSPEX_fin_iff.mpr hG)).2
      (hiso_X.familyFree_iff.mpr hX_free)
    rw [hiso_X.adjSpectralRadius_eq, eGY.adjSpectralRadius_eq] at hle_spex
    linarith
  have hcard_eq : (X n).edgeFinset.card = Y.edgeFinset.card := by omega
  exact mem_EXContains_join_bot_of_iso_join_card_eq hkn eGY hn_EX hG_free hcard_eq

/-! ### 3. Case (f) Structural Helpers -/

private lemma exists_pairwise_disjoint_stars_of_many_high_degree {U : Type*} [Fintype U]
    (Y : SimpleGraph U) [DecidableRel Y.Adj] {d M_deg : ℕ}
    (hmax : ∀ u : U, Y.degree u ≤ M_deg) (s : ℕ)
    (hmany : s * (1 + M_deg + M_deg * M_deg) <
      (Finset.univ.filter fun v : U ↦ d + 1 ≤ Y.degree v).card) :
    sigmaGraph (fun _ : Fin s ↦ starGraph (0 : Fin (d + 2))) ⊑ Y := by
  classical
  let H : Finset U := Finset.univ.filter fun v : U ↦ d + 1 ≤ Y.degree v
  have hdisj_ind : ∀ q : ℕ, q ≤ s →
      ∃ c : Fin q → U, Function.Injective c ∧ (∀ i : Fin q, c i ∈ H) ∧
        ∀ i j : Fin q, i ≠ j → Disjoint (insert (c i) (Y.neighborFinset (c i)))
          (insert (c j) (Y.neighborFinset (c j))) := by
    intro q; induction q with
    | zero => exact fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ q ih =>
      intro hqs
      obtain ⟨c, hc_inj, hcH, hc_disj⟩ := ih (Nat.le_of_succ_le hqs)
      let forbidden : Finset U := Finset.univ.biUnion fun i : Fin q ↦
        insert (c i) (Y.neighborFinset (c i) ∪
          (Y.neighborFinset (c i)).biUnion fun w ↦ Y.neighborFinset w)
      have hball : ∀ i : Fin q,
          (insert (c i) (Y.neighborFinset (c i) ∪
            (Y.neighborFinset (c i)).biUnion fun w ↦ Y.neighborFinset w)).card ≤
            1 + M_deg + M_deg * M_deg := fun i ↦ by
        have hnb1 : (Y.neighborFinset (c i)).card ≤ M_deg := by
          rw [Y.card_neighborFinset_eq_degree]; exact hmax (c i)
        have hnb2 : ((Y.neighborFinset (c i)).biUnion fun w ↦ Y.neighborFinset w).card ≤
            M_deg * M_deg :=
          Finset.card_biUnion_le.trans
            ((Finset.sum_le_sum (g := fun _ ↦ M_deg) fun w _ ↦ by
              rw [Y.card_neighborFinset_eq_degree]; exact hmax w).trans
            (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right M_deg hnb1))
        have h1 := Finset.card_insert_le (c i) (Y.neighborFinset (c i) ∪
          (Y.neighborFinset (c i)).biUnion fun w ↦ Y.neighborFinset w)
        have h2 := Finset.card_union_le (Y.neighborFinset (c i))
          ((Y.neighborFinset (c i)).biUnion fun w ↦ Y.neighborFinset w)
        omega
      have hforb_le : forbidden.card ≤ q * (1 + M_deg + M_deg * M_deg) :=
        Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ ↦ hball i).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]))
      have hq_lt : forbidden.card < H.card := by
        have hq_lt_s : q < s := by omega
        have hqs_mul := Nat.mul_lt_mul_of_pos_right hq_lt_s
          (by omega : 0 < 1 + M_deg + M_deg * M_deg)
        change _ < (Finset.univ.filter fun v : U ↦ d + 1 ≤ Y.degree v).card; omega
      obtain ⟨v, hvH, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hq_lt
      let c' : Fin (q + 1) → U := Fin.snoc c v
      have hcs : ∀ i : Fin q, c' i.castSucc = c i := fun i ↦ by simp [c']
      have hlast : c' (Fin.last q) = v := by simp [c']
      have hdisj_v : ∀ i : Fin q,
          Disjoint (insert v (Y.neighborFinset v)) (insert (c i) (Y.neighborFinset (c i))) := by
        intro i; refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          hv_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
        rcases Finset.mem_insert.mp hx1 with rfl | hxv
        · rcases Finset.mem_insert.mp hx2 with rfl | hxi
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hxi)
        · have hvx : Y.Adj x v := ((Y.mem_neighborFinset v x).mp hxv).symm
          rcases Finset.mem_insert.mp hx2 with rfl | hxi
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              ((Y.mem_neighborFinset (c i) v).mpr hvx))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨x, hxi, (Y.mem_neighborFinset x v).mpr hvx⟩))
      refine ⟨c', fun a b hab ↦ ?_, fun a ↦ ?_, fun a b hab ↦ ?_⟩
      · rcases Fin.eq_castSucc_or_eq_last a with ⟨ia, rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last b with ⟨ib, rfl⟩ | rfl
        · rw [hcs, hcs] at hab; exact congrArg Fin.castSucc (hc_inj hab)
        · rw [hcs, hlast] at hab
          exact (Finset.disjoint_left.mp (hdisj_v ia)
            (by rw [← hab]; exact Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)).elim
        · rw [hcs, hlast] at hab
          exact (Finset.disjoint_left.mp (hdisj_v ib)
            (Finset.mem_insert_self _ _) (by rw [hab]; exact Finset.mem_insert_self _ _)).elim
        · rfl
      · rcases Fin.eq_castSucc_or_eq_last a with ⟨ia, rfl⟩ | rfl
        · rw [hcs]; exact hcH ia
        · rw [hlast]; exact hvH
      · rcases Fin.eq_castSucc_or_eq_last a with ⟨ia, rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last b with ⟨ib, rfl⟩ | rfl
        · rw [hcs, hcs]; exact hc_disj ia ib fun h ↦ hab (congrArg Fin.castSucc h)
        · rw [hcs, hlast]; exact (hdisj_v ia).symm
        · rw [hcs, hlast]; exact hdisj_v ib
        · exact (hab rfl).elim
  obtain ⟨c, _, hcH, hc_disj⟩ := hdisj_ind s le_rfl
  have hcard_ge : ∀ i : Fin s, d + 1 ≤ (Y.neighborFinset (c i)).card := fun i ↦ by
    rw [Y.card_neighborFinset_eq_degree]; exact (Finset.mem_filter.mp (hcH i)).2
  let S_i : Fin s → Finset U := fun i ↦
    Classical.choose (Finset.exists_subset_card_eq (hcard_ge i))
  have hS_i_spec : ∀ i : Fin s, S_i i ⊆ Y.neighborFinset (c i) ∧ (S_i i).card = d + 1 :=
    fun i ↦ Classical.choose_spec (Finset.exists_subset_card_eq (hcard_ge i))
  let leafMap : ∀ i : Fin s, Fin (d + 1) → U := fun i j ↦
    ((S_i i).equivFinOfCardEq (hS_i_spec i).2 |>.symm j).1
  have hleaf_sub : ∀ (i : Fin s) (j : Fin (d + 1)), leafMap i j ∈ Y.neighborFinset (c i) :=
    fun i j ↦ (hS_i_spec i).1 (Subtype.coe_prop _)
  have hleaf_inj : ∀ i : Fin s, Function.Injective (leafMap i) := fun i j₁ j₂ heq ↦
    ((S_i i).equivFinOfCardEq (hS_i_spec i).2).symm.injective (Subtype.ext heq)
  let emb : (Σ _ : Fin s, Fin (d + 2)) → U := fun ⟨i, j⟩ ↦
    if hj : j = 0 then c i else leafMap i ⟨j.val - 1, by omega⟩
  have hemb_in : ∀ p : Σ _ : Fin s, Fin (d + 2),
      emb p ∈ insert (c p.1) (Y.neighborFinset (c p.1)) := by
    rintro ⟨i, j⟩; dsimp only [emb]; split_ifs
    exacts [Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (hleaf_sub i _)]
  refine ⟨⟨⟨emb, fun {p q} hpq ↦ ?_⟩, fun p q heq ↦ ?_⟩⟩
  · rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
    obtain ⟨rfl, hadj⟩ :=
      (sigmaGraph_adj_mk (fun _ : Fin s ↦ starGraph (0 : Fin (d + 2))) j₁ j₂).mp hpq
    simp only [starGraph_adj] at hadj
    rcases hadj with ⟨hne, rfl | rfl⟩
    · dsimp only [emb]; simp only [↓reduceDIte, hne.symm]
      exact (Y.mem_neighborFinset (c i₁) _).mp (hleaf_sub i₁ _)
    · dsimp only [emb]; simp only [↓reduceDIte, hne]
      exact ((Y.mem_neighborFinset (c i₁) _).mp (hleaf_sub i₁ _)).symm
  · rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
    change emb ⟨i₁, j₁⟩ = emb ⟨i₂, j₂⟩ at heq
    have hi : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hc_disj i₁ i₂ hne)
        (heq ▸ hemb_in ⟨i₁, j₁⟩) (hemb_in ⟨i₂, j₂⟩)
    subst hi; dsimp only [emb] at heq
    by_cases h1 : j₁ = 0 <;> by_cases h2 : j₂ = 0 <;> simp only [h1, h2, ↓reduceDIte] at heq
    · exact congrArg (Sigma.mk i₁) (h1.trans h2.symm)
    · have hm := hleaf_sub i₁ ⟨j₂.val - 1, by omega⟩; rw [← heq] at hm
      exact (Y.notMem_neighborFinset_self (c i₁) hm).elim
    · have hm := hleaf_sub i₁ ⟨j₁.val - 1, by omega⟩; rw [heq] at hm
      exact (Y.notMem_neighborFinset_self (c i₁) hm).elim
    · have hj1 : j₁.val ≠ 0 := fun h ↦ h1 (Fin.ext h)
      have hj2 : j₂.val ≠ 0 := fun h ↦ h2 (Fin.ext h)
      have hjv : j₁.val - 1 = j₂.val - 1 := congrArg Fin.val (hleaf_inj i₁ heq)
      exact congrArg (Sigma.mk i₁) (Fin.ext (by omega))

/-- When `K_k + (∞ · K_{1, d + 1})` is not `ℱ`-free, every `ℱ`-free join `K_k + Y` with
`Δ(Y) ≤ M_deg` has at most boundedly many vertices in `Y` of degree `≥ d + 1`. -/
theorem card_filter_deg_gt_le_of_not_familyFree_stars {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k d M_deg : ℕ} (hnot_stars : ¬ FamilyFree ℱ (infiniteJoinStars k d)) :
    ∃ B_over : ℕ, ∀ {U : Type*} [Fintype U] (Y : SimpleGraph U)
      [DecidableRel Y.Adj], FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y) →
        (∀ u : U, Y.degree u ≤ M_deg) →
          (Finset.univ.filter fun v : U ↦ d + 1 ≤ Y.degree v).card ≤ B_over := by
  classical
  obtain ⟨F, hF, s, hF_sub⟩ := exists_isContained_join_sigmaStars_fin_of_not_familyFree hnot_stars
  refine ⟨s * (1 + M_deg + M_deg * M_deg), fun {U} _ Y _ hY_free hmax ↦ ?_⟩
  by_contra! hgt
  obtain ⟨f⟩ := exists_pairwise_disjoint_stars_of_many_high_degree Y hmax s hgt
  refine hY_free F hF (hF_sub.trans ⟨⟨⟨Sum.map id f, fun {a b} hab ↦ ?_⟩,
    Function.injective_id.sumMap f.injective⟩⟩)
  rcases a with i | u <;> rcases b with i' | v
  · simpa using hab
  · simp
  · simp
  · exact join_adj_inr.mpr (f.toHom.map_adj (join_adj_inr.mp hab))

/-- Rewrites the `Finset` count `{v | X.degree v ≠ d}.card` as `Set.ncard`. -/
theorem card_deg_ne_eq_ncard {U : Type*} [Fintype U] (X : SimpleGraph U) [DecidableRel X.Adj]
    (d : ℕ) : (Finset.univ.filter fun u : U ↦ X.degree u ≠ d).card =
      {u : U | X.degree u ≠ d}.ncard := by
  classical
  have h : ({u : U | X.degree u ≠ d} : Set U) =
      (Finset.univ.filter fun u : U ↦ X.degree u ≠ d : Finset U) := by ext u; simp
  rw [h, Set.ncard_coe_finset]

/-- Handshaking bound controlling `{v | Y.degree v ≠ d}.card` in terms of `|e(X) - e(Y)|` and
the number of vertices in `Y` of degree `≥ d + 1`. -/
theorem card_deg_ne_le_of_deficit {U : Type*} [Fintype U]
    (X Y : SimpleGraph U) [DecidableRel X.Adj] [DecidableRel Y.Adj] {d B_d B_over M_Y : ℕ}
    (hY_deg : ∀ u : U, Y.degree u ≤ M_Y)
    (hX_ne : (Finset.univ.filter fun u : U ↦ X.degree u ≠ d).card ≤ B_d)
    (hY_gt : (Finset.univ.filter fun v : U ↦ d + 1 ≤ Y.degree v).card ≤ B_over) :
    (Finset.univ.filter fun v : U ↦ Y.degree v ≠ d).card ≤
      2 * ((X.edgeFinset.card : ℤ) - (Y.edgeFinset.card : ℤ)).natAbs +
        B_d * d + B_over * (M_Y + 1) := by
  classical
  have hX_sum : (d : ℤ) * (Fintype.card U : ℤ) - 2 * (X.edgeFinset.card : ℤ) ≤
      (B_d : ℤ) * (d : ℤ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset U)
      (fun u ↦ X.degree u ≠ d) (fun u ↦ (d : ℤ) - (X.degree u : ℤ))
    have h0 : ∑ u ∈ Finset.univ.filter (fun u : U ↦ ¬ X.degree u ≠ d),
        ((d : ℤ) - (X.degree u : ℤ)) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have := (Finset.mem_filter.mp hu).2; push Not at this; simp [this]
    have hbad : ∑ u ∈ Finset.univ.filter (fun u : U ↦ X.degree u ≠ d),
        ((d : ℤ) - (X.degree u : ℤ)) ≤ (B_d : ℤ) * (d : ℤ) := by
      calc ∑ u ∈ Finset.univ.filter (fun u : U ↦ X.degree u ≠ d), ((d : ℤ) - (X.degree u : ℤ))
          ≤ ∑ _u ∈ Finset.univ.filter (fun u : U ↦ X.degree u ≠ d), (d : ℤ) :=
            Finset.sum_le_sum fun u _ ↦ by linarith [Nat.cast_nonneg (α := ℤ) (X.degree u)]
        _ ≤ (B_d : ℤ) * (d : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hX_ne) (Nat.cast_nonneg _)
    have hhs_x : ∑ u : U, (X.degree u : ℤ) = 2 * (X.edgeFinset.card : ℤ) := by
      exact_mod_cast X.sum_degrees_eq_twice_card_edges
    have hconst : ∑ _u : U, (d : ℤ) = (d : ℤ) * (Fintype.card U : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hsum_all : ∑ u : U, ((d : ℤ) - (X.degree u : ℤ)) =
        (d : ℤ) * (Fintype.card U : ℤ) - 2 * (X.edgeFinset.card : ℤ) := by
      rw [Finset.sum_sub_distrib, hconst, hhs_x]
    linarith
  set S_gt : Finset U := Finset.univ.filter fun v : U ↦ d + 1 ≤ Y.degree v
  set S_lt : Finset U := Finset.univ.filter fun v : U ↦ Y.degree v < d
  have hpart : Finset.univ.filter (fun v : U ↦ Y.degree v ≠ d) = S_gt ∪ S_lt := by
    ext v; simp only [S_gt, S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hS_lt_le : (S_lt.card : ℤ) ≤ ∑ v ∈ S_lt, ((d : ℤ) - (Y.degree v : ℤ)) := by
    calc (S_lt.card : ℤ) = ∑ _v ∈ S_lt, (1 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun v hv ↦ by have := (Finset.mem_filter.mp hv).2; omega
  have hsum_d_sub : ∑ v ∈ S_lt, ((d : ℤ) - (Y.degree v : ℤ)) +
      ∑ v ∈ S_gt, ((d : ℤ) - (Y.degree v : ℤ)) =
      (d : ℤ) * (Fintype.card U : ℤ) - 2 * (Y.edgeFinset.card : ℤ) := by
    have hdisj : Disjoint S_gt S_lt := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hS_eq : Finset.univ.filter (fun v : U ↦ Y.degree v = d) = Finset.univ \ (S_gt ∪ S_lt) := by
      ext v; simp only [S_gt, S_lt, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; omega
    have hsum_all : ∑ v : U, ((d : ℤ) - (Y.degree v : ℤ)) =
        ∑ v ∈ S_gt ∪ S_lt, ((d : ℤ) - (Y.degree v : ℤ)) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (S_gt ∪ S_lt)),
        Finset.sum_eq_zero (fun v hv ↦ by rw [← hS_eq, Finset.mem_filter] at hv; simp [hv.2]),
        zero_add]
    rw [Finset.sum_union hdisj] at hsum_all
    have hhs_y : ∑ v : U, (Y.degree v : ℤ) = 2 * (Y.edgeFinset.card : ℤ) := by
      exact_mod_cast Y.sum_degrees_eq_twice_card_edges
    have hconst : ∑ _v : U, (d : ℤ) = (d : ℤ) * (Fintype.card U : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_sub_distrib, hconst, hhs_y] at hsum_all; linarith
  have hS_gt_lb : -((B_over : ℤ) * (M_Y : ℤ)) ≤ ∑ v ∈ S_gt, ((d : ℤ) - (Y.degree v : ℤ)) := by
    have h1 : -((B_over : ℤ) * (M_Y : ℤ)) ≤ -((S_gt.card : ℤ) * (M_Y : ℤ)) := by
      have : (S_gt.card : ℤ) ≤ (B_over : ℤ) := Nat.cast_le.mpr hY_gt
      have : 0 ≤ (M_Y : ℤ) := Nat.cast_nonneg M_Y; nlinarith
    have h2 : -((S_gt.card : ℤ) * (M_Y : ℤ)) = ∑ _v ∈ S_gt, (-(M_Y : ℤ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    exact h1.trans (h2 ▸ Finset.sum_le_sum fun v _ ↦ by
      have := Nat.cast_le (α := ℤ) |>.mpr (hY_deg v); linarith [Nat.cast_nonneg (α := ℤ) d])
  have hS_lt_ub : (S_lt.card : ℤ) ≤ 2 * ((X.edgeFinset.card : ℤ) - (Y.edgeFinset.card : ℤ)) +
      (B_d : ℤ) * (d : ℤ) + (B_over : ℤ) * (M_Y : ℤ) := by
    linarith [hX_sum, hS_lt_le, hsum_d_sub, hS_gt_lb]
  have hcard_union : ((Finset.univ.filter fun v : U ↦ Y.degree v ≠ d).card : ℤ) ≤
      (S_gt.card : ℤ) + (S_lt.card : ℤ) := by
    exact_mod_cast (hpart ▸ Finset.card_union_le S_gt S_lt)
  exact_mod_cast (by
    linarith [hcard_union, hS_lt_ub, (Nat.cast_le (α := ℤ)).mpr hY_gt,
      (Int.le_natAbs : (X.edgeFinset.card : ℤ) - (Y.edgeFinset.card : ℤ) ≤
        (((X.edgeFinset.card : ℤ) - (Y.edgeFinset.card : ℤ)).natAbs : ℤ))] :
    ((Finset.univ.filter fun v : U ↦ Y.degree v ≠ d).card : ℤ) ≤
      2 * (((X.edgeFinset.card : ℤ) - (Y.edgeFinset.card : ℤ)).natAbs : ℤ) +
        (B_d : ℤ) * (d : ℤ) + (B_over : ℤ) * ((M_Y : ℤ) + 1))

/-- Second-order Perron eigenweight bounds (`main2.tex` lines 460–470) for good vertices `v`
whose degree and neighbors' degrees in `Y` all equal `d`. -/
theorem good_vertex_eigenweight_bounds {U : Type*} [Fintype U] {k d m : ℕ} (hk : 1 ≤ k)
    (Y : SimpleGraph U) [DecidableRel Y.Adj] (hdeg : ∀ u : U, Y.degree u ≤ m)
    {r : ℝ} (hr_gt : (k : ℝ) + (m : ℝ) < r) {x : Fin k ⊕ U → ℝ} {z : Fin k ⊕ U}
    (hx_nn : ∀ w, 0 ≤ x w) (hx_le : ∀ w, x w ≤ 1) (hxz : x z = 1)
    (heig : ((⊤ : SimpleGraph (Fin k)).join Y).adjMatrix ℝ *ᵥ x = r • x)
    (hr_eq : r = ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius)
    {v : U} (hv_deg : Y.degree v = d) (hv_nb : ∀ w ∈ Y.neighborFinset v, Y.degree w = d) :
    (k : ℝ) / r + (k : ℝ) * (d : ℝ) / r ^ 2 + (k : ℝ) * (d : ℝ) ^ 2 / r ^ 3 ≤ x (.inr v) ∧
      x (.inr v) ≤ (k : ℝ) / r + (k : ℝ) * (d : ℝ) / r ^ 2 +
        (k : ℝ) * (d : ℝ) ^ 2 / (r ^ 2 * (r - (m : ℝ))) := by
  classical
  subst hr_eq
  obtain ⟨hinl, hinr_lb, hinr_ub1, _⟩ :=
    perron_bounds_of_join_top hk Y hdeg hr_gt hx_nn hx_le hxz heig
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr_pos : 0 < ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius := by linarith
  have hrm_pos : 0 < ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius - (m : ℝ) := by linarith
  have hnb_inr : ∀ u : U, ((⊤ : SimpleGraph (Fin k)).join Y).neighborFinset (.inr u) =
      ((Finset.univ : Finset (Fin k)).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Y.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩) := fun u ↦ by
    ext (i | w) <;> simp
  have hdisj_nb : ∀ u : U, Disjoint
      ((Finset.univ : Finset (Fin k)).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Y.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩) := fun u ↦
    Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨w, _, h⟩ := Finset.mem_map.mp h2
      simp at h
  have hstep1 : ∀ u : U, ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius * x (.inr u) =
      (k : ℝ) + ∑ w ∈ Y.neighborFinset u, x (.inr w) := fun u ↦ by
    have hrow_u := sum_neighborFinset_eq_mul_of_eigenvector heig (.inr u)
    rw [hnb_inr u, Finset.sum_union (hdisj_nb u), Finset.sum_map, Finset.sum_map] at hrow_u
    have hsum_inl : ∑ i : Fin k, x (.inl i) = (k : ℝ) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hinl i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp only [Function.Embedding.coeFn_mk] at hrow_u; linarith
  set r := ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius
  have hstep2 : r ^ 2 * x (.inr v) = (k : ℝ) * r + (k : ℝ) * (d : ℝ) +
      ∑ u ∈ Y.neighborFinset v, ∑ w ∈ Y.neighborFinset u, x (.inr w) := by
    have hmul : r * (r * x (.inr v)) =
        r * (k : ℝ) + ∑ u ∈ Y.neighborFinset v, r * x (.inr u) := by
      rw [hstep1 v, mul_add, Finset.mul_sum]
    have hsub : ∑ u ∈ Y.neighborFinset v, r * x (.inr u) = (k : ℝ) * (d : ℝ) +
        ∑ u ∈ Y.neighborFinset v, ∑ w ∈ Y.neighborFinset u, x (.inr w) := by
      rw [Finset.sum_congr rfl fun u _ ↦ hstep1 u, Finset.sum_add_distrib, Finset.sum_const,
        Y.card_neighborFinset_eq_degree, hv_deg, nsmul_eq_mul, mul_comm]
    linarith [show r ^ 2 * x (.inr v) = r * (r * x (.inr v)) by ring]
  have hsum2_lb : (d : ℝ) ^ 2 * ((k : ℝ) / r) ≤
      ∑ u ∈ Y.neighborFinset v, ∑ w ∈ Y.neighborFinset u, x (.inr w) := by
    calc (d : ℝ) ^ 2 * ((k : ℝ) / r)
        = ∑ _u ∈ Y.neighborFinset v, (d : ℝ) * ((k : ℝ) / r) := by
          rw [Finset.sum_const, Y.card_neighborFinset_eq_degree, hv_deg, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun u hu ↦
          (by rw [Finset.sum_const, Y.card_neighborFinset_eq_degree, hv_nb u hu, nsmul_eq_mul] :
            (d : ℝ) * ((k : ℝ) / r) = ∑ _w ∈ Y.neighborFinset u, ((k : ℝ) / r)).trans_le
            (Finset.sum_le_sum fun w _ ↦ hinr_lb w)
  have hsum2_ub : ∑ u ∈ Y.neighborFinset v, ∑ w ∈ Y.neighborFinset u, x (.inr w) ≤
      (d : ℝ) ^ 2 * ((k : ℝ) / (r - (m : ℝ))) := by
    calc _ ≤ ∑ _u ∈ Y.neighborFinset v, (d : ℝ) * ((k : ℝ) / (r - (m : ℝ))) :=
          Finset.sum_le_sum fun u hu ↦ (Finset.sum_le_sum fun w _ ↦ hinr_ub1 w).trans_eq (by
            rw [Finset.sum_const, Y.card_neighborFinset_eq_degree, hv_nb u hu, nsmul_eq_mul])
      _ = (d : ℝ) ^ 2 * ((k : ℝ) / (r - (m : ℝ))) := by
          rw [Finset.sum_const, Y.card_neighborFinset_eq_degree, hv_deg, nsmul_eq_mul]; ring
  constructor
  · have hdiv : ((k : ℝ) * r + (k : ℝ) * (d : ℝ) + (d : ℝ) ^ 2 * ((k : ℝ) / r)) / r ^ 2 ≤
        x (.inr v) := (div_le_iff₀ (by positivity : 0 < r ^ 2)).mpr (by linarith [hstep2, hsum2_lb])
    refine le_trans (le_of_eq ?_) hdiv
    field_simp [hr_pos.ne']
  · have hdiv : x (.inr v) ≤ ((k : ℝ) * r + (k : ℝ) * (d : ℝ) +
        (d : ℝ) ^ 2 * ((k : ℝ) / (r - (m : ℝ)))) / r ^ 2 :=
      (le_div_iff₀ (by positivity : 0 < r ^ 2)).mpr (by linarith [hstep2, hsum2_ub])
    refine hdiv.trans_eq ?_
    field_simp [hr_pos.ne', hrm_pos.ne']

/-- Splits the quadratic-form difference of two graph joins `G₂.join H₂` and `G₁.join H₁` into left
and right summands. -/
theorem dotProduct_join_sub_join_mulVec' {A B : Type*} [Fintype A] [Fintype B]
    (G₁ G₂ : SimpleGraph A) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (H₁ H₂ : SimpleGraph B) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (x : A ⊕ B → ℝ) :
    x ⬝ᵥ (((G₂.join H₂).adjMatrix ℝ - (G₁.join H₁).adjMatrix ℝ) *ᵥ x) =
      (x ∘ Sum.inl) ⬝ᵥ ((G₂.adjMatrix ℝ - G₁.adjMatrix ℝ) *ᵥ (x ∘ Sum.inl)) +
        (x ∘ Sum.inr) ⬝ᵥ ((H₂.adjMatrix ℝ - H₁.adjMatrix ℝ) *ᵥ (x ∘ Sum.inr)) := by
  rw [dotProduct_adjMatrix_sub_mulVec (G₁.join H₁) (G₂.join H₂) x x,
    dotProduct_adjMatrix_sub_mulVec G₁ G₂ (x ∘ Sum.inl) (x ∘ Sum.inl),
    dotProduct_adjMatrix_sub_mulVec H₁ H₂ (x ∘ Sum.inr) (x ∘ Sum.inr), Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp only [join_adj_inl, join_adj_inr, join_adj_inl_inr, join_adj_inr_inl, ↓reduceIte,
    sub_self, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Function.comp_apply]

/-- Uniform eigenweight upper bound `k / r + 2 k m / r²` on the right part of `K_k + Y` when
`2 m ≤ r`. -/
theorem join_inr_le_add_two_mul' {U : Type*} [Fintype U] {k m : ℕ} {Y : SimpleGraph U}
    [DecidableRel Y.Adj] {r : ℝ} (hr_pos : 0 < r) (h2m : 2 * (m : ℝ) ≤ r)
    (hdeg : ∀ u : U, Y.degree u ≤ m) {x : Fin k ⊕ U → ℝ}
    (hinr_ub : ∀ u : U, x (.inr u) ≤
      (k : ℝ) * (1 / r + (Y.degree u : ℝ) / (r * (r - (m : ℝ))))) (u : U) :
    (x ∘ Sum.inr) u ≤ (k : ℝ) / r + 2 * (k : ℝ) * (m : ℝ) / r ^ 2 := by
  have hrm_ge : r / 2 ≤ r - (m : ℝ) := by linarith
  have hd_le : (Y.degree u : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hdeg u)
  have h1 : (Y.degree u : ℝ) / (r * (r - (m : ℝ))) ≤ (m : ℝ) / (r * (r / 2)) :=
    div_le_div₀ (Nat.cast_nonneg _) hd_le (by positivity)
      (mul_le_mul_of_nonneg_left hrm_ge hr_pos.le)
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)
  have h3 : (k : ℝ) * ((m : ℝ) / (r * (r / 2))) = 2 * (k : ℝ) * (m : ℝ) / r ^ 2 := by
    field_simp [hr_pos.ne']
  have hexp : (k : ℝ) * (1 / r + (Y.degree u : ℝ) / (r * (r - (m : ℝ)))) =
      (k : ℝ) / r + (k : ℝ) * ((Y.degree u : ℝ) / (r * (r - (m : ℝ)))) := by ring
  change x (.inr u) ≤ (k : ℝ) / r + 2 * (k : ℝ) * (m : ℝ) / r ^ 2
  linarith [hinr_ub u]

/-- Given `s ⊆ u` and `s.card ≤ n ≤ u.card`, produces an intermediate finset `s ⊆ t ⊆ u` of
cardinality `n`. -/
theorem exists_between_card_eq {α : Type*} {s u : Finset α}
    (hsu : s ⊆ u) {n : ℕ} (hsn : s.card ≤ n) (hnu : n ≤ u.card) :
    ∃ t : Finset α, s ⊆ t ∧ t ⊆ u ∧ t.card = n := by
  classical
  have hrem : n - s.card ≤ (u \ s).card := by
    have := Finset.card_sdiff_add_card_eq_card hsu; omega
  obtain ⟨w, hw_sub, hw_card⟩ := Finset.exists_subset_card_eq hrem
  refine ⟨s ∪ w, Finset.subset_union_left,
    Finset.union_subset hsu (hw_sub.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxs hxw ↦
    (Finset.mem_sdiff.mp (hw_sub hxw)).2 hxs), hw_card]
  omega

end Papers.arxiv_2401_07266
