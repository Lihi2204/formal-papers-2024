module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, Hilal Hama Karim, Gaurav
   Kucheriya, "On Turán-Type Problems and the Abstract Chromatic Number", arXiv:2410.09617v1,
   https://arxiv.org/abs/2410.09617v1, DOI: https://doi.org/10.37236/13541. Original paper
   copyright (c) 2024 Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09617.ParameterClosure

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Weakly and Strongly `k`-ESS-Stable Transfer and Erdős–Simonovits Stability

Formalization of Section 2 Theorem 2.1 (`k`-ESS-stable transfer) and the Section 3 Erdős–Simonovits
edge-count stability benchmark of Dániel Gerbner, Hilal Hama Karim, and Gaurav Kucheriya,
*On Turán-type problems and the abstract chromatic number*
(`main.tex`, lines 166–177 and 258).

## Main declarations

- **Theorem 2.1 (`k`-ESS-stable, `Papers.«arxiv-2410.09617»`)**: `GraphParameter.IsWeaklyESSStable`,
  `GraphParameter.IsStronglyESSStable`, `GraphParameter.IsWeaklyESSStableWrt`,
  `GraphParameter.IsStronglyESSStableWrt`, `GraphParameter.IsStronglyESSStable.isWeaklyESSStable`,
  `GraphParameter.IsStronglyESSStable.wrt_of_isSuitable`,
  `exists_counterexample_weaklyESSStable_suitable`,
  `GraphParameter.IsWeaklyESSStable.wrt_of_isHereditary`,
  `GraphParameter.IsWeaklyESSStable.wrt_of_isSuitable_of_minPart`,
  `isStronglyESSStable_edgeCountParameter`.

## Source correspondence

Corresponds to `main.tex` (in `Papers.«arxiv-2410.09617»`):
- Lines 166–177 (Theorem 2.1): `GraphParameter.IsWeaklyESSStable`,
  `GraphParameter.IsStronglyESSStable`, `GraphParameter.IsWeaklyESSStableWrt`,
  `GraphParameter.IsStronglyESSStableWrt`, `GraphParameter.IsStronglyESSStable.wrt_of_isSuitable`,
  `exists_counterexample_weaklyESSStable_suitable`,
  `GraphParameter.IsWeaklyESSStable.wrt_of_isHereditary`,
  `GraphParameter.IsWeaklyESSStable.wrt_of_isSuitable_of_minPart`.
- Section 3, line 258 (Erdős–Simonovits stability of edge counting):
  `isStronglyESSStable_edgeCountParameter`.
-/

public section

namespace Papers.arxiv_2410_09617

open Filter Asymptotics Finset SimpleGraph

section StabilityTransfer

/-- A graph parameter `h` is **weakly `k`-ESS-stable** if `h` is weakly `k`-ESS and for every
finite `k`-chromatic graph `F`, every sequence of `F`-free graphs `G n` on `Fin n` with
`h (G n) ≥ (1 - o(1)) g_h(n, F)` is within `o(n ^ 2)` edge edits of a sequence of complete
`(k - 1)`-partite graphs. -/
@[expose]
def GraphParameter.IsWeaklyESSStable (h : GraphParameter) (k : ℕ) : Prop :=
  h.IsWeaklyESS k ∧
  ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
    ∀ G : ∀ n, SimpleGraph (Fin n),
      (∀ᶠ n in atTop, F.Free (G n)) →
      (∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
        ∀ᶠ n in atTop, (1 - ε n) * turanTypeFun h n F ≤ h (G n)) →
      ∃ T : ∀ n, SimpleGraph (Fin n),
        (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (T n)) ∧
        (fun n ↦ (editDist (G n) (T n) : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2)

lemma GraphParameter.isWeaklyESSStable_def (h : GraphParameter) (k : ℕ) :
    h.IsWeaklyESSStable k ↔ h.IsWeaklyESS k ∧
      ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
        ∀ G : ∀ n, SimpleGraph (Fin n),
          (∀ᶠ n in atTop, F.Free (G n)) →
          (∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
            ∀ᶠ n in atTop, (1 - ε n) * turanTypeFun h n F ≤ h (G n)) →
          ∃ T : ∀ n, SimpleGraph (Fin n),
            (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (T n)) ∧
            (fun n ↦ (editDist (G n) (T n) : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2) :=
  Iff.rfl

/-- A graph parameter `h` is **strongly `k`-ESS-stable** if `h` is strongly `k`-ESS and for every
finite `k`-chromatic graph `F`, every sequence of `F`-free graphs `G n` on `Fin n` with
`h (G n) ≥ (1 - o(1)) g_h(n, F)` is within `o(n ^ 2)` edge edits of graphs isomorphic to
`turanGraph n (k - 1)`. -/
@[expose]
def GraphParameter.IsStronglyESSStable (h : GraphParameter) (k : ℕ) : Prop :=
  h.IsStronglyESS k ∧
  ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
    ∀ G : ∀ n, SimpleGraph (Fin n),
      (∀ᶠ n in atTop, F.Free (G n)) →
      (∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
        ∀ᶠ n in atTop, (1 - ε n) * turanTypeFun h n F ≤ h (G n)) →
      ∃ T : ∀ n, SimpleGraph (Fin n),
        (∀ᶠ n in atTop, Nonempty (T n ≃g turanGraph n (k - 1))) ∧
        (fun n ↦ (editDist (G n) (T n) : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2)

lemma GraphParameter.isStronglyESSStable_def (h : GraphParameter) (k : ℕ) :
    h.IsStronglyESSStable k ↔ h.IsStronglyESS k ∧
      ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
        ∀ G : ∀ n, SimpleGraph (Fin n),
          (∀ᶠ n in atTop, F.Free (G n)) →
          (∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
            ∀ᶠ n in atTop, (1 - ε n) * turanTypeFun h n F ≤ h (G n)) →
          ∃ T : ∀ n, SimpleGraph (Fin n),
            (∀ᶠ n in atTop, Nonempty (T n ≃g turanGraph n (k - 1))) ∧
            (fun n ↦ (editDist (G n) (T n) : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2) :=
  Iff.rfl

/-- A graph parameter `h` is **weakly `k`-ESS-stable with respect to `P`** if every sequence of
allowed graphs `G n` on `Fin n` with `h (G n) ≥ (1 - o(1)) g_h(n, P)` is within `o(n ^ 2)` edge
edits of a sequence of complete `(k - 1)`-partite graphs. -/
@[expose]
def GraphParameter.IsWeaklyESSStableWrt (h : GraphParameter) (k : ℕ) (P : GraphPartition) : Prop :=
  ∀ G : ∀ n, SimpleGraph (Fin n),
    (∀ᶠ n in atTop, P.allowed (G n)) →
    (∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in atTop, (1 - ε n) * partitionTuranFun h n P ≤ h (G n)) →
    ∃ T : ∀ n, SimpleGraph (Fin n),
      (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (T n)) ∧
      (fun n ↦ (editDist (G n) (T n) : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2)

/-- A graph parameter `h` is **strongly `k`-ESS-stable with respect to `P`** if every sequence of
allowed graphs `G n` on `Fin n` with `h (G n) ≥ (1 - o(1)) g_h(n, P)` is within `o(n ^ 2)` edge
edits of graphs isomorphic to `turanGraph n (k - 1)`. -/
@[expose]
def GraphParameter.IsStronglyESSStableWrt (h : GraphParameter) (k : ℕ)
    (P : GraphPartition) : Prop :=
  ∀ G : ∀ n, SimpleGraph (Fin n),
    (∀ᶠ n in atTop, P.allowed (G n)) →
    (∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in atTop, (1 - ε n) * partitionTuranFun h n P ≤ h (G n)) →
    ∃ T : ∀ n, SimpleGraph (Fin n),
      (∀ᶠ n in atTop, Nonempty (T n ≃g turanGraph n (k - 1))) ∧
      (fun n ↦ (editDist (G n) (T n) : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2)

/-- Every strongly `k`-ESS-stable graph parameter is weakly `k`-ESS-stable. -/
theorem GraphParameter.IsStronglyESSStable.isWeaklyESSStable {h : GraphParameter} {k : ℕ}
    (hStab : h.IsStronglyESSStable k) : h.IsWeaklyESSStable k := by
  have hk2 : 2 ≤ k := hStab.1.two_le
  refine ⟨hStab.1.isWeaklyESS, fun {W} _ F hF G hfree hlb ↦ ?_⟩
  obtain ⟨T, hT_iso, hT_dist⟩ := hStab.2 F hF G hfree hlb
  refine ⟨T, hT_iso.mono fun n ⟨e⟩ ↦ ?_, hT_dist⟩
  exact (isCompleteMultipartiteWithParts_congr e (k - 1)).mpr
    (isCompleteMultipartiteWithParts_turanGraph n (by omega))

private lemma exists_turanTypeFun_approx_of_partition {h : GraphParameter} {P : GraphPartition}
    {m : ℕ} {F : SimpleGraph (Fin m)} {T₀ : ∀ n, SimpleGraph (Fin n)}
    (hT₀_all : ∀ᶠ n in atTop, P.allowed (T₀ n))
    (hT₀_o : (fun n ↦ turanTypeFun h n F - h (T₀ n)) =o[atTop] (fun n ↦ h (T₀ n)))
    {G : ∀ n, SimpleGraph (Fin n)} {ε : ℕ → ℝ}
    (hε_o : ε =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hG_lb : ∀ᶠ n in atTop, (1 - ε n) * partitionTuranFun h n P ≤ h (G n)) :
    ∃ ε' : ℕ → ℝ, ε' =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in atTop, (1 - ε' n) * turanTypeFun h n F ≤ h (G n) := by
  let δ : ℕ → ℝ := fun n ↦
    if h (T₀ n) = 0 then 0 else (turanTypeFun h n F - h (T₀ n)) / h (T₀ n)
  have hδ_o : δ =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [isLittleO_iff] at hT₀_o ⊢
    intro c hc
    filter_upwards [hT₀_o hc] with n hn
    dsimp only [δ]
    split_ifs with h0
    · simp [hc.le]
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr h0)]
      simpa using hn
  have hturan_eq : ∀ᶠ n in atTop, turanTypeFun h n F = (1 + δ n) * h (T₀ n) := by
    filter_upwards [hT₀_o.bound one_pos] with n hn
    dsimp only [δ]
    split_ifs with h0
    · simp only [h0, norm_zero, mul_zero, norm_le_zero_iff, sub_zero] at hn
      simp [h0, hn]
    · field_simp; ring
  let ε' : ℕ → ℝ := fun n ↦ (ε n + δ n) / (1 + δ n)
  have hδ_small : ∀ᶠ n in atTop, ‖δ n‖ ≤ 1 / 2 :=
    by simpa using hδ_o.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hε_small : ∀ᶠ n in atTop, ‖ε n‖ ≤ 1 / 2 :=
    by simpa using hε_o.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hε'_o : ε' =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [isLittleO_iff] at hε_o hδ_o ⊢
    intro c hc
    have hc4 : (0 : ℝ) < c / 4 := by positivity
    filter_upwards [hε_o hc4, hδ_o hc4, hδ_small] with n hεn hδn hδhalf
    have hden : (1 / 2 : ℝ) ≤ 1 + δ n := by linarith [(abs_le.mp hδhalf).1]
    have hnum : ‖ε n + δ n‖ ≤ (c / 2) * 1 := by
      have h1 := norm_add_le (ε n) (δ n)
      simp only [Real.norm_of_nonneg zero_le_one] at hεn hδn
      linarith
    have hpos1δ : 0 < 1 + δ n := by linarith
    dsimp only [ε']
    rw [norm_div, Real.norm_of_nonneg hpos1δ.le, div_le_iff₀ hpos1δ]
    simp only [Real.norm_of_nonneg zero_le_one]
    nlinarith
  refine ⟨ε', hε'_o, ?_⟩
  filter_upwards [hT₀_all, hG_lb, hturan_eq, hδ_small, hε_small]
    with n hn_all hn_G hn_eq hδhalf hεhalf
  have h1_sub_ε : 0 ≤ 1 - ε n := by linarith [(abs_le.mp hεhalf).2]
  have h1_add_δ : (1 / 2 : ℝ) ≤ 1 + δ n := by linarith [(abs_le.mp hδhalf).1]
  have h1_sub_ε' : 1 - ε' n = (1 - ε n) / (1 + δ n) := by
    dsimp only [ε']; field_simp; ring
  have hlow : h (T₀ n) ≤ partitionTuranFun h n P := le_partitionTuranFun h hn_all
  calc (1 - ε' n) * turanTypeFun h n F
      = ((1 - ε n) / (1 + δ n)) * ((1 + δ n) * h (T₀ n)) := by rw [h1_sub_ε', hn_eq]
    _ = (1 - ε n) * h (T₀ n) := by field_simp
    _ ≤ (1 - ε n) * partitionTuranFun h n P := mul_le_mul_of_nonneg_left hlow h1_sub_ε
    _ ≤ h (G n) := hn_G

private lemma chromaticNumber_turanGraph_eq' {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (turanGraph m k).chromaticNumber = (k : ℕ∞) := by
  have hnz : NeZero k := ⟨by omega⟩
  apply le_antisymm (Colorable.turanGraph m k).chromaticNumber_le
  have hhom : (⊤ : SimpleGraph (Fin k)) →g turanGraph m k :=
    ⟨Fin.castLEEmb hkm, fun {a b} hab ↦ by
      dsimp; simp only [turanGraph_adj, Fin.val_castLE,
        Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2]
      exact Fin.val_ne_of_ne hab⟩
  simpa using chromaticNumber_mono_of_hom hhom

private lemma exists_turanGraph_witness' {P : GraphPartition} {k : ℕ}
    (hk2 : 2 ≤ k) (hSk : P.IsSuitableAt k) :
    ∃ m : ℕ, (turanGraph m k).chromaticNumber = (k : ℕ∞) ∧
      ∀ n (G : SimpleGraph (Fin n)), P.allowed G → (turanGraph m k).Free G := by
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hSk.2.2
  exact ⟨max m₁ k, chromaticNumber_turanGraph_eq' (by omega) (le_max_right m₁ k),
    fun n G hG ↦ hm₁ (max m₁ k) (le_max_left m₁ k) G hG⟩

/-- **Theorem 2.1 (strong case)**: if `h` is strongly `k`-ESS-stable and `P` is a suitable
`GraphPartition` of abstract chromatic number `k`, then `h` is strongly `k`-ESS-stable with respect
to `P`. -/
theorem GraphParameter.IsStronglyESSStable.wrt_of_isSuitable {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hStab : h.IsStronglyESSStable k) (hSuit : P.IsSuitable)
    (hChi : P.abstractChromaticNumber = (k : ℕ∞)) : h.IsStronglyESSStableWrt k P := by
  have hk2 : 2 ≤ k := hStab.1.two_le
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hSk.2.1
  obtain ⟨m, hF_chi, hfree⟩ := exists_turanGraph_witness' hk2 hSk
  have hall : ∀ᶠ n in atTop, P.allowed (turanGraph n (k - 1)) :=
    eventually_atTop.mpr ⟨(k - 1) * m₀, fun n hn ↦ hm₀ m₀ le_rfl (turanGraph n (k - 1))
      (isCompleteMultipartiteWithMinPart_turanGraph (by omega) hn)⟩
  intro G hG_all ⟨ε, hε_o, hG_lb⟩
  have hG_free : ∀ᶠ n in atTop, (turanGraph m k).Free (G n) :=
    hG_all.mono fun n hn ↦ hfree n (G n) hn
  exact hStab.2 (turanGraph m k) hF_chi G hG_free
    (exists_turanTypeFun_approx_of_partition hall (hStab.1.2 (turanGraph m k) hF_chi) hε_o hG_lb)

/-- **Repaired weak Theorem 2.1 (hereditary case)**: if `h` is weakly `k`-ESS-stable and `P` is a
hereditary suitable `GraphPartition` with abstract chromatic number `k`, then `h` is weakly
`k`-ESS-stable with respect to `P`. -/
theorem GraphParameter.IsWeaklyESSStable.wrt_of_isHereditary {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hStab : h.IsWeaklyESSStable k) (hHer : P.IsHereditary)
    (hSuit : P.IsSuitable) (hChi : P.abstractChromaticNumber = (k : ℕ∞)) :
    h.IsWeaklyESSStableWrt k P := by
  have hk2 : 2 ≤ k := hStab.1.two_le
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨m, hF_chi, hfree⟩ := exists_turanGraph_witness' hk2 hSk
  obtain ⟨T₀, hT₀_parts, hT₀_o⟩ := hStab.1 (turanGraph m k) hF_chi
  have hall : ∀ᶠ n in atTop, P.allowed (T₀ n) :=
    hT₀_parts.mono fun _ hTn ↦ hHer.allowed_completeMultipartite_of_isSuitableAt hSk hTn
  intro G hG_all ⟨ε, hε_o, hG_lb⟩
  have hG_free : ∀ᶠ n in atTop, (turanGraph m k).Free (G n) :=
    hG_all.mono fun n hn ↦ hfree n (G n) hn
  exact hStab.2 (turanGraph m k) hF_chi G hG_free
    (exists_turanTypeFun_approx_of_partition hall hT₀_o hε_o hG_lb)

/-- **Repaired weak Theorem 2.1 (large-part witness case)**: if `h` is weakly `k`-ESS-stable and
every weak-ESS witness sequence `T` admits an asymptotically equivalent sequence `T'` of complete
`(k - 1)`-partite graphs whose minimum part sizes tend to infinity, then `h` is weakly
`k`-ESS-stable with respect to any suitable partition `P` of abstract chromatic number `k`. -/
theorem GraphParameter.IsWeaklyESSStable.wrt_of_isSuitable_of_minPart {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hStab : h.IsWeaklyESSStable k) (hSuit : P.IsSuitable)
    (hChi : P.abstractChromaticNumber = (k : ℕ∞))
    (hMin : ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
      ∀ T : ∀ n, SimpleGraph (Fin n),
        (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (T n)) →
        (fun n ↦ turanTypeFun h n F - h (T n)) =o[atTop] (fun n ↦ h (T n)) →
        ∃ T' : ∀ n, SimpleGraph (Fin n),
          (∀ m : ℕ, ∀ᶠ n in atTop, IsCompleteMultipartiteWithMinPart (k - 1) m (T' n)) ∧
          (fun n ↦ h (T n) - h (T' n)) =o[atTop] (fun n ↦ h (T' n))) :
    h.IsWeaklyESSStableWrt k P := by
  have hk2 : 2 ≤ k := hStab.1.two_le
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hSk.2.1
  obtain ⟨m, hF_chi, hfree⟩ := exists_turanGraph_witness' hk2 hSk
  obtain ⟨T₀, hT₀_parts, hT₀_o⟩ := hStab.1 (turanGraph m k) hF_chi
  obtain ⟨T', hT'_min, hTT'_o⟩ := hMin (turanGraph m k) hF_chi T₀ hT₀_parts hT₀_o
  have hT₀_bigO : (fun n ↦ h (T₀ n)) =O[atTop] (fun n ↦ h (T' n)) := by
    simpa [sub_add_cancel] using hTT'_o.isBigO.add (isBigO_refl (fun n ↦ h (T' n)) atTop)
  have hF_o : (fun n ↦ turanTypeFun h n (turanGraph m k) - h (T' n)) =o[atTop]
      (fun n ↦ h (T' n)) := by
    simpa [sub_add_sub_cancel] using (hT₀_o.trans_isBigO hT₀_bigO).add hTT'_o
  have hall : ∀ᶠ n in atTop, P.allowed (T' n) :=
    (hT'_min m₀).mono fun _ hm ↦ hm₀ m₀ le_rfl _ hm
  intro G hG_all ⟨ε, hε_o, hG_lb⟩
  have hG_free : ∀ᶠ n in atTop, (turanGraph m k).Free (G n) :=
    hG_all.mono fun n hn ↦ hfree n (G n) hn
  exact hStab.2 (turanGraph m k) hF_chi G hG_free
    (exists_turanTypeFun_approx_of_partition hall hF_o hε_o hG_lb)

private lemma not_two_vertices_degree_ge_two_star {V : Type} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (e : G ≃g completeBipartiteGraph (Fin 1) (Fin (m - 1)))
    {u v : V} (huv : u ≠ v) (hu : 2 ≤ G.degree u) (hv : 2 ≤ G.degree v) : False := by
  classical
  rw [← e.degree_eq u] at hu
  rw [← e.degree_eq v] at hv
  have hne : e u ≠ e v := e.injective.ne huv
  have h_inr_deg : ∀ b : Fin (m - 1),
      (completeBipartiteGraph (Fin 1) (Fin (m - 1))).degree (Sum.inr b) ≤ 1 := fun b ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hsub : (completeBipartiteGraph (Fin 1) (Fin (m - 1))).neighborFinset (Sum.inr b) ⊆
        {Sum.inl 0} := by
      intro x hx; rw [mem_neighborFinset] at hx
      cases x with
      | inl c => simp [Fin.ext_iff]
      | inr d => simp at hx
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  rcases h1 : e u with a | b <;> rcases h2 : e v with a' | b'
  · exact hne (h1.trans ((congrArg Sum.inl (Subsingleton.elim a a')).trans h2.symm))
  · have := h_inr_deg b'; rw [h2] at hv; omega
  · have := h_inr_deg b; rw [h1] at hu; omega
  · have := h_inr_deg b; rw [h1] at hu; omega

private def twoDisjointBipartite (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    let m := n / 4
    (u.1 < m ∧ m ≤ v.1 ∧ v.1 < 2 * m) ∨ (m ≤ u.1 ∧ u.1 < 2 * m ∧ v.1 < m) ∨
    (2 * m ≤ u.1 ∧ u.1 < 3 * m ∧ 3 * m ≤ v.1 ∧ v.1 < 4 * m) ∨
    (3 * m ≤ u.1 ∧ u.1 < 4 * m ∧ 2 * m ≤ v.1 ∧ v.1 < 3 * m)
  symm := ⟨fun _ _ h ↦ by dsimp at h ⊢; tauto⟩
  loopless := ⟨fun _ h ↦ by dsimp at h; omega⟩

private lemma twoDisjointBipartite_cliqueFree_three (n : ℕ) :
    (twoDisjointBipartite n).CliqueFree 3 := by
  let c : (twoDisjointBipartite n).Coloring (Fin 2) :=
    Coloring.mk (fun u ↦ if u.1 < n / 4 ∨ (2 * (n / 4) ≤ u.1 ∧ u.1 < 3 * (n / 4)) then 0 else 1)
      fun {u v} huv ↦ by
        dsimp [twoDisjointBipartite] at huv
        split_ifs <;> simp_all <;> omega
  exact c.colorable.cliqueFree (by simp)

private lemma card_block_fin {n : ℕ} (k : ℕ) (hk : (k + 1) * (n / 4) ≤ n) :
    (univ.filter (fun u : Fin n ↦ k * (n / 4) ≤ u.1 ∧ u.1 < (k + 1) * (n / 4))).card = n / 4 := by
  have hsucc : (k + 1) * (n / 4) = k * (n / 4) + n / 4 := Nat.succ_mul k (n / 4)
  trans (univ : Finset (Fin (n / 4))).card
  · refine Finset.card_bij'
      (fun (y : Fin n) hy ↦ (⟨y.1 - k * (n / 4), by
        have hy' := (Finset.mem_filter.mp hy).2; omega⟩ : Fin (n / 4)))
      (fun (i : Fin (n / 4)) _ ↦ (⟨k * (n / 4) + i.1, by have := i.2; omega⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.2; omega⟩)
      (fun y hy ↦ by
        have hy' := (Finset.mem_filter.mp hy).2
        exact Fin.ext (by dsimp; omega))
      (fun i _ ↦ Fin.ext (by dsimp; omega))
  · simp

private lemma twoDisjointBipartite_not_isStar {n : ℕ} (hn : 8 ≤ n)
    {m : ℕ} (e : twoDisjointBipartite n ≃g completeBipartiteGraph (Fin 1) (Fin (m - 1))) :
    False := by
  classical
  have hm : 2 ≤ n / 4 := by omega
  let u₀ : Fin n := ⟨0, by omega⟩
  let v₀ : Fin n := ⟨2 * (n / 4), by omega⟩
  have hne : u₀ ≠ v₀ := by simp [u₀, v₀, Fin.ext_iff]; omega
  have hdeg_u : 2 ≤ (twoDisjointBipartite n).degree u₀ := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : univ.filter (fun u : Fin n ↦ 1 * (n / 4) ≤ u.1 ∧ u.1 < 2 * (n / 4)) ⊆
        (twoDisjointBipartite n).neighborFinset u₀ := by
      intro y hy; have hy' := (Finset.mem_filter.mp hy).2
      rw [mem_neighborFinset]; dsimp [twoDisjointBipartite, u₀]; omega
    exact hm.trans ((card_block_fin 1 (by omega)).symm.trans_le (Finset.card_le_card hsub))
  have hdeg_v : 2 ≤ (twoDisjointBipartite n).degree v₀ := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : univ.filter (fun u : Fin n ↦ 3 * (n / 4) ≤ u.1 ∧ u.1 < 4 * (n / 4)) ⊆
        (twoDisjointBipartite n).neighborFinset v₀ := by
      intro y hy; have hy' := (Finset.mem_filter.mp hy).2
      rw [mem_neighborFinset]; dsimp [twoDisjointBipartite, v₀]; omega
    exact hm.trans ((card_block_fin 3 (by omega)).symm.trans_le (Finset.card_le_card hsub))
  exact not_two_vertices_degree_ge_two_star e hne hdeg_u hdeg_v

private lemma card_symmDiff_ge_of_disjoint_sets {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hdiff : ∀ u ∈ A, ∀ v ∈ B, ¬ (G.Adj u v ↔ H.Adj u v)) :
    A.card * B.card ≤ #(symmDiff G.edgeFinset H.edgeFinset) := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p : V × V ↦ s(p.1, p.2))
    (fun ⟨u, v⟩ hp ↦ ?_) (fun ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq ↦ ?_)
  · rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
    simp only [Finset.mem_coe, Finset.mem_symmDiff, mem_edgeFinset]
    have hnd := hdiff u hu v hv
    by_cases hG : G.Adj u v
    · exact Or.inl ⟨hG, fun hH ↦ hnd ⟨fun _ ↦ hH, fun _ ↦ hG⟩⟩
    · exact Or.inr ⟨by_contra fun hH ↦ hnd ⟨fun h ↦ (hG h).elim, fun h ↦ (hH h).elim⟩, hG⟩
  · rcases Finset.mem_product.mp hp₁ with ⟨hu₁, hv₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hu₂, hv₂⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hdisj hu₁ hv₂)

private lemma editDist_twoDisjointBipartite_ge {n : ℕ} (hn : 8 ≤ n)
    {T : SimpleGraph (Fin n)} (hT : IsCompleteMultipartiteWithParts 2 T) :
    ((n / 4) / 2) ^ 2 ≤ editDist (twoDisjointBipartite n) T := by
  classical
  rw [editDist_def]
  obtain ⟨V, _, ⟨e⟩⟩ := hT
  let g : Fin n → Fin 2 := fun v ↦ (e v).1
  have hT_iff : ∀ u v : Fin n, T.Adj u v ↔ g u ≠ g v := fun u v ↦ e.map_rel_iff.symm
  let m := n / 4
  let q := m / 2
  let X₁ : Finset (Fin n) := univ.filter (fun u ↦ 0 * m ≤ u.1 ∧ u.1 < 1 * m)
  let Y₁ : Finset (Fin n) := univ.filter (fun u ↦ 1 * m ≤ u.1 ∧ u.1 < 2 * m)
  let X₂ : Finset (Fin n) := univ.filter (fun u ↦ 2 * m ≤ u.1 ∧ u.1 < 3 * m)
  let Y₂ : Finset (Fin n) := univ.filter (fun u ↦ 3 * m ≤ u.1 ∧ u.1 < 4 * m)
  have hX₁ : X₁.card = m := card_block_fin 0 (by omega)
  have hY₁ : Y₁.card = m := card_block_fin 1 (by omega)
  have hX₂ : X₂.card = m := card_block_fin 2 (by omega)
  have hY₂ : Y₂.card = m := card_block_fin 3 (by omega)
  have hsplit : ∀ (B : Finset (Fin n)), B.card = m →
      q ≤ (B.filter (fun u ↦ g u = 0)).card ∨ q ≤ (B.filter (fun u ↦ g u = 1)).card := fun B hB ↦ by
    have hsum := Finset.card_filter_add_card_filter_not (s := B) (p := fun u ↦ g u = 0)
    have hnot : B.filter (fun u ↦ ¬ g u = 0) = B.filter (fun u ↦ g u = 1) := by
      ext u; simp only [Finset.mem_filter, and_congr_right_iff]
      intro _; have h2 := (g u).2
      have h01 : (g u).1 = 0 ∨ (g u).1 = 1 := by omega
      rcases h01 with h0 | h1
      · simp [Fin.ext_iff, h0]
      · simp [Fin.ext_iff, h1]
    rw [hnot, hB] at hsum; dsimp [q]; omega
  have hdisj_X₁Y₁ : Disjoint X₁ Y₁ := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_X₂Y₂ : Disjoint X₂ Y₂ := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_12 : Disjoint (X₁ ∪ Y₁) (X₂ ∪ Y₂) := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
    simp only [Finset.mem_union, X₁, Y₁, X₂, Y₂, Finset.mem_filter] at h1 h2; omega
  have hadj_X₁Y₁ : ∀ u ∈ X₁, ∀ v ∈ Y₁, (twoDisjointBipartite n).Adj u v := fun u hu v hv ↦ by
    have := (Finset.mem_filter.mp hu).2; have := (Finset.mem_filter.mp hv).2
    dsimp [twoDisjointBipartite]; omega
  have hadj_X₂Y₂ : ∀ u ∈ X₂, ∀ v ∈ Y₂, (twoDisjointBipartite n).Adj u v := fun u hu v hv ↦ by
    have := (Finset.mem_filter.mp hu).2; have := (Finset.mem_filter.mp hv).2
    dsimp [twoDisjointBipartite]; omega
  have hnadj_12 : ∀ u ∈ X₁ ∪ Y₁, ∀ v ∈ X₂ ∪ Y₂, ¬ (twoDisjointBipartite n).Adj u v :=
    fun u hu v hv hadj ↦ by
      simp only [Finset.mem_union, X₁, Y₁, X₂, Y₂, Finset.mem_filter] at hu hv
      dsimp [twoDisjointBipartite] at hadj; omega
  rw [show ((n / 4) / 2) ^ 2 = q * q from sq q]
  by_cases h0_1 : q ≤ (X₁.filter (fun u ↦ g u = 0)).card ∧ q ≤ (Y₁.filter (fun u ↦ g u = 0)).card
  · exact (Nat.mul_le_mul h0_1.1 h0_1.2).trans
      (card_symmDiff_ge_of_disjoint_sets
        (hdisj_X₁Y₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        fun u hu v hv ↦ by
          have hu' := Finset.mem_filter.mp hu; have hv' := Finset.mem_filter.mp hv
          rw [hT_iff]; simp [hadj_X₁Y₁ u hu'.1 v hv'.1, hu'.2, hv'.2])
  by_cases h1_1 : q ≤ (X₁.filter (fun u ↦ g u = 1)).card ∧ q ≤ (Y₁.filter (fun u ↦ g u = 1)).card
  · exact (Nat.mul_le_mul h1_1.1 h1_1.2).trans
      (card_symmDiff_ge_of_disjoint_sets
        (hdisj_X₁Y₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        fun u hu v hv ↦ by
          have hu' := Finset.mem_filter.mp hu; have hv' := Finset.mem_filter.mp hv
          rw [hT_iff]; simp [hadj_X₁Y₁ u hu'.1 v hv'.1, hu'.2, hv'.2])
  by_cases h0_2 : q ≤ (X₂.filter (fun u ↦ g u = 0)).card ∧ q ≤ (Y₂.filter (fun u ↦ g u = 0)).card
  · exact (Nat.mul_le_mul h0_2.1 h0_2.2).trans
      (card_symmDiff_ge_of_disjoint_sets
        (hdisj_X₂Y₂.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        fun u hu v hv ↦ by
          have hu' := Finset.mem_filter.mp hu; have hv' := Finset.mem_filter.mp hv
          rw [hT_iff]; simp [hadj_X₂Y₂ u hu'.1 v hv'.1, hu'.2, hv'.2])
  by_cases h1_2 : q ≤ (X₂.filter (fun u ↦ g u = 1)).card ∧ q ≤ (Y₂.filter (fun u ↦ g u = 1)).card
  · exact (Nat.mul_le_mul h1_2.1 h1_2.2).trans
      (card_symmDiff_ge_of_disjoint_sets
        (hdisj_X₂Y₂.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        fun u hu v hv ↦ by
          have hu' := Finset.mem_filter.mp hu; have hv' := Finset.mem_filter.mp hv
          rw [hT_iff]; simp [hadj_X₂Y₂ u hu'.1 v hv'.1, hu'.2, hv'.2])
  have hA0 : q ≤ ((X₁ ∪ Y₁).filter (fun u ↦ g u = 0)).card := by
    rcases hsplit X₁ hX₁ with hX0 | hX1
    · exact hX0.trans
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
    · have hY0 : q ≤ (Y₁.filter (fun u ↦ g u = 0)).card :=
        (hsplit Y₁ hY₁).resolve_right fun hY1 ↦ h1_1 ⟨hX1, hY1⟩
      exact hY0.trans
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right))
  have hB1 : q ≤ ((X₂ ∪ Y₂).filter (fun u ↦ g u = 1)).card := by
    rcases hsplit X₂ hX₂ with hX0 | hX1
    · have hY1 : q ≤ (Y₂.filter (fun u ↦ g u = 1)).card :=
        (hsplit Y₂ hY₂).resolve_left fun hY0 ↦ h0_2 ⟨hX0, hY0⟩
      exact hY1.trans
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right))
    · exact hX1.trans
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
  exact (Nat.mul_le_mul hA0 hB1).trans
    (card_symmDiff_ge_of_disjoint_sets
      (hdisj_12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      fun u hu v hv ↦ by
        have hu' := Finset.mem_filter.mp hu; have hv' := Finset.mem_filter.mp hv
        rw [hT_iff]; simp [hnadj_12 u hu'.1 v hv'.1, hu'.2, hv'.2])

/-- **Theorem 2.1 counterexample (weak case)**: weak `3`-ESS-stability does not transfer to an
arbitrary suitable `GraphPartition` of abstract chromatic number `3`. -/
theorem exists_counterexample_weaklyESSStable_suitable :
    ∃ (h : GraphParameter) (P : GraphPartition),
      h.IsWeaklyESSStable 3 ∧ P.IsSuitable ∧ P.abstractChromaticNumber = 3 ∧
        ¬ h.IsWeaklyESSStableWrt 3 P := by
  classical
  let isStar {V : Type} (G : SimpleGraph V) : Prop :=
    ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (m - 1)))
  have isStar_congr : ∀ ⦃V W : Type⦄ {G : SimpleGraph V} {H : SimpleGraph W},
      G ≃g H → (isStar G ↔ isStar H) := fun _ _ _ _ e ↦
    ⟨fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨e.symm.trans f⟩⟩, fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨e.trans f⟩⟩⟩
  let h : GraphParameter :=
    { toFun := fun {V} _ G ↦ if isStar G then 2 * (Fintype.card V : ℝ)
        else if IsCompleteMultipartiteWithParts 2 G then 1 else (Fintype.card V : ℝ)
      congr_iso := fun {V W} _ _ G H e ↦ by
        simp only [isStar_congr e, Fintype.card_congr e.toEquiv,
          isCompleteMultipartiteWithParts_congr e] }
  let A : GraphClass := fun {V} G ↦ G.CliqueFree 3 ∧ ¬ isStar G
  have hA_iso : IsGraphClass A := fun V W G H e ⟨hcf, hns⟩ ↦
    ⟨hcf.comap e.symm.isContained, fun hs ↦ hns ((isStar_congr e).mpr hs)⟩
  let P := GraphPartition.ofAllowed A hA_iso
  have hStar_parts : ∀ {V : Type} {G : SimpleGraph V},
      isStar G → IsCompleteMultipartiteWithParts 2 G := fun {_} {G} ⟨m, _, ⟨e⟩⟩ ↦ by
    rw [isCompleteMultipartiteWithParts_congr e, isCompleteMultipartiteWithParts_iff]
    exact ⟨IsCompleteMultipartite.completeBipartiteGraph _ _,
      (CompleteBipartiteGraph.bicoloring _ _).colorable⟩
  have hWeakStab : h.IsWeaklyESSStable 3 := by
    refine ⟨fun W _ F hF ↦ ?_, fun W _ F hF G hG_free ⟨ε, hε_o, hG_lb⟩ ↦ ?_⟩
    · have hnot2 : ¬ F.Colorable 2 := by rw [← chromaticNumber_le_iff_colorable, hF]; decide
      let T : ∀ n, SimpleGraph (Fin n) := fun n ↦ if hn : 1 ≤ n then
        (completeBipartiteGraph (Fin 1) (Fin (n - 1))).comap
          (finSumFinEquiv.trans (finCongr (by omega : 1 + (n - 1) = n))).symm else ⊥
      have hT_iso : ∀ {n : ℕ}, 1 ≤ n →
          Nonempty (T n ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1))) := fun {n} hn ↦ by
        simp only [T, hn, ↓reduceDIte]; exact ⟨Iso.comap _ _⟩
      have hT_free : ∀ {n : ℕ}, 1 ≤ n → F.Free (T n) := fun {n} hn ↦ by
        obtain ⟨e⟩ := hT_iso hn; rw [free_congr .refl e]
        exact free_of_colorable hnot2 (CompleteBipartiteGraph.bicoloring _ _).colorable
      have hT_eq : ∀ᶠ n in atTop, turanTypeFun h n F - h (T n) = 0 := by
        refine eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
        have histar : isStar (T n) := ⟨n, hn, hT_iso (by omega)⟩
        have hTn_val : h (T n) = 2 * (n : ℝ) := by
          change (if isStar (T n) then _ else _) = _
          simp only [histar, ↓reduceIte, Fintype.card_fin]
        have hupp : turanTypeFun h n F ≤ h (T n) := by
          rw [turanTypeFun_def]; refine csSup_le ⟨h (T n), T n, @hT_free n (by omega), rfl⟩ ?_
          rintro _ ⟨G', _, rfl⟩; rw [hTn_val]
          change (if isStar G' then _ else _) ≤ _
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          split_ifs <;> (try simp only [Fintype.card_fin]) <;> linarith
        have hlb_T : h (T n) ≤ turanTypeFun h n F := le_turanTypeFun h (@hT_free n (by omega))
        linarith
      exact ⟨T, eventually_atTop.mpr ⟨2, fun n hn ↦ hStar_parts ⟨n, hn, hT_iso (by omega)⟩⟩,
        (isLittleO_zero _ _).congr' (hT_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl⟩
    · have hnot2 : ¬ F.Colorable 2 := by rw [← chromaticNumber_le_iff_colorable, hF]; decide
      have hG_star : ∀ᶠ n in atTop, isStar (G n) := by
        filter_upwards [eventually_ge_atTop 2, hε_o.bound (by norm_num : (0 : ℝ) < 1 / 4),
          hG_lb] with n hn2 hεn hlb
        let T₀ : SimpleGraph (Fin n) := (completeBipartiteGraph (Fin 1) (Fin (n - 1))).comap
          (finSumFinEquiv.trans (finCongr (by omega : 1 + (n - 1) = n))).symm
        have hT₀_iso : Nonempty (T₀ ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1))) :=
          ⟨Iso.comap _ _⟩
        have hT₀_free : F.Free T₀ := by
          obtain ⟨e⟩ := hT₀_iso; rw [free_congr .refl e]
          exact free_of_colorable hnot2 (CompleteBipartiteGraph.bicoloring _ _).colorable
        have hT₀_val : h T₀ = 2 * (n : ℝ) := by
          have hs0 : isStar T₀ := ⟨n, hn2, hT₀_iso⟩
          change (if isStar T₀ then _ else _) = _
          simp only [hs0, ↓reduceIte, Fintype.card_fin]
        have htur_ge : 2 * (n : ℝ) ≤ turanTypeFun h n F :=
          hT₀_val ▸ le_turanTypeFun h hT₀_free
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hε_abs := (abs_le.mp (by simpa using hεn : |ε n| ≤ 1 / 4)).2
        by_contra hns
        have hGn_le : h (G n) ≤ (n : ℝ) := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          change (if isStar (G n) then _ else _) ≤ _
          simp only [hns, ↓reduceIte]
          split_ifs <;> (try simp only [Fintype.card_fin]) <;> linarith
        change (1 - ε n) * turanTypeFun h n F ≤ h (G n) at hlb
        nlinarith
      refine ⟨G, hG_star.mono fun _ hs ↦ hStar_parts hs, ?_⟩
      simp only [editDist_self, Nat.cast_zero]
      exact isLittleO_zero _ _
  have hSuitAt : P.IsSuitableAt 3 := by
    refine ⟨by omega, eventually_atTop.mpr ⟨2, fun n hn W _ G hG ↦ ?_⟩,
      eventually_atTop.mpr ⟨3, fun n hn W _ G hG ⟨f⟩ ↦ ?_⟩⟩
    · obtain ⟨V, _, hcard, ⟨e⟩⟩ := hG
      refine ⟨(cliqueFree_completeMultipartiteGraph V (by simp)).comap e.isContained, ?_⟩
      rintro ⟨m, hm, ⟨f⟩⟩
      have hiso := e.symm.trans f
      have hdeg_ge : ∀ i : Fin 2, ∀ x : V i,
          2 ≤ (completeMultipartiteGraph V).degree ⟨i, x⟩ := fun i x ↦ by
        rw [← card_neighborFinset_eq_degree]
        let j : Fin 2 := if i = 0 then 1 else 0
        have hij : i ≠ j := by fin_cases i <;> simp [j]
        have hsub : (univ.image (fun y : V j ↦ (⟨j, y⟩ : Σ k, V k))) ⊆
            (completeMultipartiteGraph V).neighborFinset ⟨i, x⟩ := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨y, -, rfl⟩
          simp [mem_neighborFinset, hij]
        have himg : (univ.image (fun y : V j ↦ (⟨j, y⟩ : Σ k, V k))).card =
            Fintype.card (V j) := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦
            eq_of_heq (Sigma.mk.inj_iff.mp h).2), Finset.card_univ]
        exact (hn.trans (hcard j)).trans (himg ▸ Finset.card_le_card hsub)
      have hv0 : Nonempty (V 0) := Fintype.card_pos_iff.mp (by have := hcard 0; omega)
      have hv1 : Nonempty (V 1) := Fintype.card_pos_iff.mp (by have := hcard 1; omega)
      exact not_two_vertices_degree_ge_two_star hiso
        (show (⟨0, Classical.arbitrary (V 0)⟩ : Σ k, V k) ≠
          ⟨1, Classical.arbitrary (V 1)⟩ by simp)
        (hdeg_ge 0 _) (hdeg_ge 1 _)
    · rw [GraphPartition.ofAllowed_allowed] at hG
      have htop3 : (⊤ : SimpleGraph (Fin 3)) ⊑ turanGraph n 3 :=
        ⟨⟨⟨Fin.castLEEmb hn, fun {a b} hab ↦ by
          dsimp; simp only [turanGraph_adj, Fin.val_castLE,
            Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2]
          exact Fin.val_ne_of_ne hab⟩, (Fin.castLEEmb hn).injective⟩⟩
      exact (not_cliqueFree_iff_top_isContained 3).mpr (htop3.trans ⟨f⟩) hG.1
  refine ⟨h, P, hWeakStab, Or.inr ⟨3, hSuitAt⟩, hSuitAt.abstractChromaticNumber_eq,
    fun hWrt ↦ ?_⟩
  have hH_all : ∀ᶠ n in atTop, P.allowed (twoDisjointBipartite n) :=
    eventually_atTop.mpr ⟨8, fun n hn ↦ ⟨twoDisjointBipartite_cliqueFree_three n,
      fun ⟨m, _, ⟨e⟩⟩ ↦ twoDisjointBipartite_not_isStar hn e⟩⟩
  have hH_val : ∀ᶠ n in atTop, partitionTuranFun h n P = (n : ℝ) ∧
      h (twoDisjointBipartite n) = (n : ℝ) := by
    refine eventually_atTop.mpr ⟨8, fun n hn ↦ ?_⟩
    have hns : ¬ isStar (twoDisjointBipartite n) :=
      fun ⟨m, _, ⟨e⟩⟩ ↦ twoDisjointBipartite_not_isStar hn e
    have hnc : ¬ IsCompleteMultipartiteWithParts 2 (twoDisjointBipartite n) := by
      intro hc
      have hdist := editDist_twoDisjointBipartite_ge hn hc
      rw [editDist_self] at hdist
      have : 1 ≤ ((n / 4) / 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      omega
    have hval : h (twoDisjointBipartite n) = (n : ℝ) := by
      change (if isStar (twoDisjointBipartite n) then _ else _) = _
      simp only [hns, hnc, ↓reduceIte, Fintype.card_fin]
    have hall : P.allowed (twoDisjointBipartite n) :=
      ⟨twoDisjointBipartite_cliqueFree_three n, hns⟩
    refine ⟨le_antisymm ?_ (hval ▸ le_partitionTuranFun h hall), hval⟩
    rw [partitionTuranFun_def]
    refine csSup_le ⟨h (twoDisjointBipartite n), twoDisjointBipartite n, hall, rfl⟩ ?_
    rintro _ ⟨G', hG', rfl⟩
    change (if isStar G' then _ else _) ≤ (n : ℝ)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    simp only [hG'.2, ↓reduceIte]
    split_ifs <;> (try simp only [Fintype.card_fin]) <;> linarith
  obtain ⟨T, hT_parts, hT_o⟩ := hWrt twoDisjointBipartite hH_all
    ⟨fun _ ↦ 0, isLittleO_zero _ _, hH_val.mono fun n ⟨hp, hv⟩ ↦ by
      change (1 - 0) * partitionTuranFun h n P ≤ h (twoDisjointBipartite n)
      rw [hp, hv]; linarith⟩
  obtain ⟨n, hn16, hTn_part, hTn_o⟩ := ((eventually_ge_atTop 16).and
    (hT_parts.and (hT_o.bound (by norm_num : (0 : ℝ) < 1 / 512)))).exists
  have hdist_ge : (1 / 256 : ℝ) * (n : ℝ) ^ 2 ≤ (editDist (twoDisjointBipartite n) (T n) : ℝ) := by
    have hnat : ((n / 4) / 2) ^ 2 ≤ editDist (twoDisjointBipartite n) (T n) :=
      editDist_twoDisjointBipartite_ge (by omega) hTn_part
    have hq_ge : (n : ℝ) / 16 ≤ (((n / 4) / 2 : ℕ) : ℝ) := by
      have h1 : n / 8 ≤ (n / 4) / 2 := by omega
      have hdiv_eq : (n : ℝ) = 8 * ((n / 8 : ℕ) : ℝ) + ((n % 8 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod n 8).symm
      have hmod : ((n % 8 : ℕ) : ℝ) ≤ 7 := by
        have := Nat.mod_lt n (by norm_num : 0 < 8); exact_mod_cast (by omega : n % 8 ≤ 7)
      have h3 : ((n / 8 : ℕ) : ℝ) ≤ (((n / 4) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have hn_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      linarith
    have hn_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hsq1 : ((n : ℝ) / 16) ^ 2 ≤ (((n / 4) / 2 : ℕ) : ℝ) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hq_ge hq_ge (by positivity) (Nat.cast_nonneg _)
    have hsq2 : (((n / 4) / 2 : ℕ) : ℝ) ^ 2 ≤ (editDist (twoDisjointBipartite n) (T n) : ℝ) := by
      exact_mod_cast hnat
    linarith [show ((n : ℝ) / 16) ^ 2 = (1 / 256 : ℝ) * (n : ℝ) ^ 2 by ring]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hTn_o
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    positivity
  linarith

private lemma turanGraph_free_of_chromaticNumber_eq' {W : Type} {F : SimpleGraph W} {k : ℕ}
    (hk : 2 ≤ k) (hF : F.chromaticNumber = (k : ℕ∞)) (n : ℕ) :
    F.Free (turanGraph n (k - 1)) := by
  have hnz : NeZero (k - 1) := ⟨by omega⟩
  have hnot : ¬ F.Colorable (k - 1) := by
    rw [← chromaticNumber_le_iff_colorable, hF]
    intro hle; exact absurd (Nat.cast_le.mp hle) (by omega)
  exact free_of_colorable hnot (Colorable.turanGraph n (k - 1))

private lemma cast_choose_two_le_sq_div_two (n : ℕ) :
    (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    have hdiv := Nat.div_mul_le_self (n * (n - 1)) 2
    have hmul := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    nlinarith
  have hr : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
  linarith

/-- **Intended-domain benchmark (Erdős–Simonovits stability)**: for every `k ≥ 3`, counting edges
(`edgeCountParameter`) is strongly `k`-ESS-stable under standard Lean axioms. -/
theorem isStronglyESSStable_edgeCountParameter {k : ℕ} (hk : 3 ≤ k) :
    edgeCountParameter.IsStronglyESSStable k := by
  classical
  refine ⟨isStronglyESS_edgeCountParameter hk, fun {W} _ F hF G hG_free ⟨ε, hε_o, hG_lb⟩ ↦ ?_⟩
  let ℓ := k - 1
  have hℓ : 2 ≤ ℓ := by omega
  have hF_chi : F.chromaticNumber = ((ℓ + 1 : ℕ) : ℕ∞) := by
    rw [hF]; congr 1; omega
  let S : ∀ n, Finset (SimpleGraph (Fin n)) := fun n ↦
    univ.filter (fun H ↦ Nonempty (H ≃g turanGraph n ℓ))
  have hSne : ∀ n, (S n).Nonempty := fun n ↦
    ⟨turanGraph n ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨SimpleGraph.Iso.refl⟩⟩⟩
  let T : ∀ n, SimpleGraph (Fin n) := fun n ↦
    (Finset.exists_min_image (S n) (fun H ↦ editDist (G n) H) (hSne n)).choose
  have hT_iso : ∀ n, Nonempty (T n ≃g turanGraph n ℓ) := fun n ↦
    (Finset.mem_filter.mp
      (Finset.exists_min_image (S n) (fun H ↦ editDist (G n) H) (hSne n)).choose_spec.1).2
  have hT_min : ∀ n (H : SimpleGraph (Fin n)), Nonempty (H ≃g turanGraph n ℓ) →
      editDist (G n) (T n) ≤ editDist (G n) H := fun n H hH ↦
    (Finset.exists_min_image (S n) (fun H ↦ editDist (G n) H) (hSne n)).choose_spec.2 H
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩)
  refine ⟨T, Eventually.of_forall hT_iso, ?_⟩
  rw [isLittleO_iff]
  intro c hc
  let δ : ℝ := min (c / 4) 1
  have hδ : 0 < δ := by positivity
  let η : ℝ := min (δ / 4) (δ ^ 2 / (8 * (ℓ : ℝ)))
  have hη : 0 < η := by positivity
  obtain ⟨δ_es, hδ_es, N₀, hestab⟩ :=
    exists_colorable_sub_of_free_card_edgeFinset_ge.{0, 0} F (by omega : 1 ≤ ℓ) hF_chi hη
  let ζ : ℝ := min η (δ_es / 4)
  have hζ : 0 < ζ := by positivity
  have hturan_low : ∀ᶠ (n : ℕ) in atTop, (1 / 8 : ℝ) * (n : ℝ) ^ 2 ≤
      ((turanGraph n ℓ).edgeFinset.card : ℝ) := by
    refine eventually_atTop.mpr ⟨max 1 ℓ, fun n hn ↦ ?_⟩
    have hsub := sub_le_card_edgeFinset_turanGraph_real n ℓ (by omega)
    have hdiv : 1 / (ℓ : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hℓ)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 ℓ).trans hn
    have hℓn : (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right 1 ℓ).trans hn
    have hℓn2 : (ℓ : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hcoef : (1 / 2 : ℝ) * ((n : ℝ) ^ 2 / 2) ≤ (1 - 1 / (ℓ : ℝ)) * ((n : ℝ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hG_edges_lb : ∀ᶠ n in atTop,
      ((turanGraph n ℓ).edgeFinset.card : ℝ) - ζ * (n : ℝ) ^ 2 ≤ ((G n).edgeFinset.card : ℝ) := by
    filter_upwards [hG_lb, hε_o.bound (show 0 < ζ / 2 by positivity), hturan_low]
      with n hlb hεn htur
    simp only [Real.norm_of_nonneg zero_le_one, mul_one] at hεn
    have h1_sub_ε : 1 - ζ / 2 ≤ 1 - ε n := by linarith [(abs_le.mp hεn).2]
    have htur_le : ((turanGraph n ℓ).edgeFinset.card : ℝ) ≤
        turanTypeFun edgeCountParameter n F := by
      simpa [edgeCountParameter_apply, ℓ] using
        le_turanTypeFun edgeCountParameter
          (turanGraph_free_of_chromaticNumber_eq' (by omega) hF n)
    have htur_nn : (0 : ℝ) ≤ ((turanGraph n ℓ).edgeFinset.card : ℝ) := Nat.cast_nonneg _
    have hn_sq_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have h1 : (1 - ζ / 2) * ((turanGraph n ℓ).edgeFinset.card : ℝ) ≤
        edgeCountParameter (G n) := by
      have hpos_coef : 0 ≤ 1 - ζ / 2 := by
        have hζ_η : ζ ≤ η := min_le_left _ _
        have hη_δ : η ≤ δ / 4 := min_le_left _ _
        have hδ_1 : δ ≤ 1 := min_le_right _ _
        linarith
      exact (mul_le_mul_of_nonneg_left htur_le hpos_coef).trans
        ((mul_le_mul_of_nonneg_right h1_sub_ε (htur_nn.trans htur_le)).trans hlb)
    have h2 : ((turanGraph n ℓ).edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hch := (turanGraph n ℓ).card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin] at hch
      have hch_r : ((turanGraph n ℓ).edgeFinset.card : ℝ) ≤ (n.choose 2 : ℝ) := by
        exact_mod_cast hch
      have hch2 := cast_choose_two_le_sq_div_two n
      linarith [sq_nonneg (n : ℝ)]
    rw [edgeCountParameter_apply] at h1
    nlinarith
  have hG_choose_lb : ∀ᶠ n in atTop,
      (1 - 1 / (ℓ : ℝ) - δ_es) * ((Fintype.card (Fin n)).choose 2 : ℝ) ≤
        ((G n).edgeFinset.card : ℝ) := by
    obtain ⟨M_ch, hM_ch⟩ := exists_nat_ge ((ℓ : ℝ) / (2 * δ_es) + 1)
    filter_upwards [eventually_ge_atTop (max 1 M_ch), hG_edges_lb] with n hn hedges
    rw [Fintype.card_fin]
    have hsub := sub_le_card_edgeFinset_turanGraph_real n ℓ (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 M_ch).trans hn
    have hℓ_bound : (ℓ : ℝ) / 8 ≤ (δ_es / 4) * (n : ℝ) ^ 2 := by
      have h1 : (ℓ : ℝ) / (2 * δ_es) ≤ (n : ℝ) := by
        have : (M_ch : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right 1 M_ch).trans hn
        linarith
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ δ_es / 4 by positivity)
      have hcancel : (δ_es / 4) * ((ℓ : ℝ) / (2 * δ_es)) = (ℓ : ℝ) / 8 := by field_simp; ring
      linarith
    have hchoose_le := cast_choose_two_le_sq_div_two n
    have hζ_le : ζ ≤ δ_es / 4 := min_le_right _ _
    by_cases hneg : 1 - 1 / (ℓ : ℝ) - δ_es < 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
    · have hcoef_nonneg : 0 ≤ 1 - 1 / (ℓ : ℝ) - δ_es := not_lt.mp hneg
      have h1 : (1 - 1 / (ℓ : ℝ) - δ_es) * (n.choose 2 : ℝ) ≤
          (1 - 1 / (ℓ : ℝ) - δ_es) * ((n : ℝ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hchoose_le hcoef_nonneg
      have hexp_c : (1 - 1 / (ℓ : ℝ) - δ_es) * ((n : ℝ) ^ 2 / 2) =
          (1 - 1 / (ℓ : ℝ)) * ((n : ℝ) ^ 2 / 2) - (δ_es / 2) * (n : ℝ) ^ 2 := by ring
      have hζ_mul : ζ * (n : ℝ) ^ 2 ≤ (δ_es / 4) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hζ_le (sq_nonneg _)
      linarith
  obtain ⟨N_large, hN_large⟩ := exists_nat_ge (2 * (ℓ : ℝ) / δ + 1)
  filter_upwards [eventually_ge_atTop (max N₀ N_large), hG_free, hG_edges_lb, hG_choose_lb]
    with n hn hfree hedges hchoose
  have hn_N₀ : N₀ ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact (le_max_left N₀ N_large).trans hn
  obtain ⟨G', instG', hG'_le, hG'_col, hG'_del⟩ := hestab (G n) hn_N₀ hfree hchoose
  let _ : DecidableRel G'.Adj := instG'
  rw [Fintype.card_fin] at hG'_del
  have hζ_le_η : ζ ≤ η := min_le_left _ _
  have hη_le_δ : η ≤ δ / 4 := min_le_left _ _
  have hη_le_sq : η ≤ δ ^ 2 / (8 * (ℓ : ℝ)) := min_le_right _ _
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hε_small : 2 * (ℓ : ℝ) * (η + ζ) ≤ δ ^ 2 / 2 := by
    have h1 : η + ζ ≤ 2 * η := by linarith
    have h2 : 2 * (ℓ : ℝ) * (2 * η) = 4 * (ℓ : ℝ) * η := by ring
    have h3 : 4 * (ℓ : ℝ) * (δ ^ 2 / (8 * (ℓ : ℝ))) = δ ^ 2 / 2 := by field_simp; ring
    nlinarith
  have hn_large : 2 * (ℓ : ℝ) ≤ δ * (n : ℝ) := by
    have h1 : 2 * (ℓ : ℝ) / δ ≤ (n : ℝ) := by
      have : (N_large : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₀ N_large).trans hn
      linarith
    linarith [(div_le_iff₀ hδ).mp h1]
  obtain ⟨T', hT'_iso, hT'_dist⟩ := exists_editDist_turanGraph_le_of_colorable_sub
    (by omega : 1 ≤ ℓ) hG'_le hG'_col hδ hG'_del hedges hε_small hn_large
  have hmin_r : (editDist (G n) (T n) : ℝ) ≤ (editDist (G n) T' : ℝ) :=
    Nat.cast_le.mpr (hT_min n T' hT'_iso)
  have hδ_le_c : δ ≤ c / 4 := min_le_left _ _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (n : ℝ)]

end StabilityTransfer

end Papers.arxiv_2410_09617
