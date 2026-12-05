module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Brennecke, Adrien Schertzer, "On
   the Replica Symmetry of a Variant of the Sherrington-Kirkpatrick Spin Glass",
   arXiv:2412.04336, https://arxiv.org/abs/2412.04336, DOI: https://doi.org/10.1214/25-ecp697.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04336.FreeEnergyBound
public import Papers.arxiv_2412_04336.SliceConcentration

/-!
# Main Theorem: Failure of the de Almeida–Thouless Criterion in Bolthausen's SK Toy Model

Main replica symmetry breaking theorem and explicit supercritical inverse-temperature interval
for Christian Brennecke and Adrien Schertzer, *On the Replica Symmetry of a Variant of the
Sherrington-Kirkpatrick Spin Glass* (`main.tex`, lines 139–141 and 272–275).

## Main declarations

- `Papers.arxiv_2412_04336.mem_bolthausenATSet_and_notMem_bolthausenHighTempSet_of_mem_Ioo`:
  explicit supercritical interval $(2(1 - m^2)^{-1}\sqrt{I(m)}, (1 - m^2)^{-1}] \subseteq
  \mathrm{AT}_m \setminus \mathrm{HT}_m$ for $m \in (-1, 1)$ with $|m| > m_*$.
- `Papers.arxiv_2412_04336.exists_mem_bolthausenATSet_notMem_bolthausenHighTempSet`:
  existence of $\beta \in \mathrm{AT}_m \setminus \mathrm{HT}_m$ for every $m \in (-1, 1)$
  with $|m| > m_*$.
- `Papers.arxiv_2412_04336.intendedDomain_witness_nine_tenths`:
  concrete intended-domain joint witness at $m = 9/10$ and $\beta = 100/19$.

## Source correspondence

In `main.tex` (`arXiv:2412.04336`):
- Lines 139–141 and lines 272–275:
  `mem_bolthausenATSet_and_notMem_bolthausenHighTempSet_of_mem_Ioo`,
  `exists_mem_bolthausenATSet_notMem_bolthausenHighTempSet`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers.arxiv_2412_04336.ErrataCounterexamples`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2412_04336

/-- Explicit supercritical inverse-temperature interval: for every $m \in (-1, 1)$ with
$|m| > m_*$, every $\beta \in (2(1 - m^2)^{-1}\sqrt{I(m)}, (1 - m^2)^{-1}]$ lies in
$\mathrm{AT}_m$ and outside $\mathrm{HT}_m$. -/
theorem mem_bolthausenATSet_and_notMem_bolthausenHighTempSet_of_mem_Ioo {m β : ℝ}
    (hm : m ∈ Set.Ioo (-1) 1) (hmag : bolthausenCriticalMag < |m|)
    (hβ : β ∈ Set.Ioc (2 * (1 - m ^ 2)⁻¹ * Real.sqrt (bolthausenBinaryEntropy m))
      ((1 - m ^ 2)⁻¹)) :
    β ∈ bolthausenATSet m ∧ β ∉ bolthausenHighTempSet m := by
  wlog hm_pos : 0 < m generalizing m
  · have hm_ne : m ≠ 0 := by
      rintro rfl; simp only [abs_zero] at hmag; linarith [bolthausenCriticalMag_pos]
    have hneg_pos : 0 < -m := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hm_pos) hm_ne)
    have hneg_mem : -m ∈ Set.Ioo (-1) 1 := ⟨by linarith [hm.2], by linarith [hm.1]⟩
    have hneg_mag : bolthausenCriticalMag < |-m| := by simpa [abs_neg] using hmag
    have hneg_β : β ∈ Set.Ioc (2 * (1 - (-m) ^ 2)⁻¹ * Real.sqrt (bolthausenBinaryEntropy (-m)))
        ((1 - (-m) ^ 2)⁻¹) := by
      simpa [neg_sq, bolthausenBinaryEntropy_neg] using hβ
    simpa [bolthausenATSet_neg, bolthausenHighTempSet_neg] using
      this hneg_mem hneg_mag hneg_β hneg_pos
  have hm_crit : m ∈ Set.Ioo bolthausenCriticalMag 1 := ⟨by rwa [abs_of_pos hm_pos] at hmag, hm.2⟩
  refine ⟨?_, ?_⟩
  · rw [bolthausenATSet_eq_Icc hm]
    have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
    have hβc_nn : 0 ≤ 2 * (1 - m ^ 2)⁻¹ * Real.sqrt (bolthausenBinaryEntropy m) := by positivity
    exact ⟨hβc_nn.trans hβ.1.le, hβ.2⟩
  · intro hHT
    have hev_lt := eventually_limsup_bolthausenRestrictedFreeEnergy_lt_zero hm_crit hβ.1
    have hev_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Filter.limsup (fun N : ℕ ↦ bolthausenRestrictedFreeEnergy N β m ε) atTop = 0 := by
      filter_upwards [eventually_mem_nhdsWithin] with ε hε
      exact (tendsto_bolthausenRestrictedFreeEnergy_of_mem_highTempSet hm hHT hε).limsup_eq
    obtain ⟨ε, hlt, heq⟩ := (hev_lt.and hev_eq).exists
    linarith

/-- Main theorem: for every magnetization $m \in (-1, 1)$ with $|m| > m_*$,
where $m_* > 0$ is uniquely defined by $I(m_*) = 1/4$, there exists an inverse temperature
$\beta \in \mathrm{AT}_m$ such that $\beta \notin \mathrm{HT}_m$. -/
theorem exists_mem_bolthausenATSet_notMem_bolthausenHighTempSet {m : ℝ}
    (hm : m ∈ Set.Ioo (-1) 1) (hmag : bolthausenCriticalMag < |m|) :
    ∃ β ∈ bolthausenATSet m, β ∉ bolthausenHighTempSet m := by
  have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
  have hI_nonneg : 0 ≤ bolthausenBinaryEntropy m :=
    (bolthausenBinaryEntropy_mem_Icc ⟨hm.1.le, hm.2.le⟩).1
  have hI_lt : bolthausenBinaryEntropy m < 1 / 4 :=
    (bolthausenBinaryEntropy_lt_quarter_iff ⟨hm.1.le, hm.2.le⟩).mpr hmag
  have hsqrt_lt : Real.sqrt (bolthausenBinaryEntropy m) < 1 / 2 := by
    calc Real.sqrt (bolthausenBinaryEntropy m) < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt hI_nonneg (by linarith)
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hβc_lt : 2 * (1 - m ^ 2)⁻¹ * Real.sqrt (bolthausenBinaryEntropy m) < (1 - m ^ 2)⁻¹ := by
    nlinarith [inv_pos.mpr hm1]
  exact ⟨(1 - m ^ 2)⁻¹,
    mem_bolthausenATSet_and_notMem_bolthausenHighTempSet_of_mem_Ioo hm hmag ⟨hβc_lt, le_rfl⟩⟩

/-- Concrete intended-domain joint witness: at $m = 9/10 \in (-1, 1)$, we have $|m| > m_*$, and
$\beta = 100/19 = (1 - (9/10)^2)^{-1}$ satisfies $\beta \in \mathrm{AT}_{9/10}$ and
$\beta \notin \mathrm{HT}_{9/10}$. -/
theorem intendedDomain_witness_nine_tenths :
    (9 / 10 : ℝ) ∈ Set.Ioo (-1) 1 ∧
      bolthausenCriticalMag < |(9 / 10 : ℝ)| ∧
      (100 / 19 : ℝ) ∈ bolthausenATSet (9 / 10) ∧
      (100 / 19 : ℝ) ∉ bolthausenHighTempSet (9 / 10) := by
  have hm : (9 / 10 : ℝ) ∈ Set.Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hmag : bolthausenCriticalMag < |(9 / 10 : ℝ)| := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
    exact bolthausenCriticalMag_lt_nine_tenths
  have hinv : (1 - (9 / 10 : ℝ) ^ 2)⁻¹ = 100 / 19 := by norm_num
  have hI_nonneg : 0 ≤ bolthausenBinaryEntropy (9 / 10) :=
    (bolthausenBinaryEntropy_mem_Icc ⟨hm.1.le, hm.2.le⟩).1
  have hI_lt : bolthausenBinaryEntropy (9 / 10) < 1 / 4 :=
    (bolthausenBinaryEntropy_lt_quarter_iff ⟨hm.1.le, hm.2.le⟩).mpr hmag
  have hsqrt_lt : Real.sqrt (bolthausenBinaryEntropy (9 / 10)) < 1 / 2 := by
    calc Real.sqrt (bolthausenBinaryEntropy (9 / 10)) < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt hI_nonneg (by linarith)
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hβc_lt : 2 * (1 - (9 / 10 : ℝ) ^ 2)⁻¹ *
      Real.sqrt (bolthausenBinaryEntropy (9 / 10)) < 100 / 19 := by
    rw [hinv]; linarith
  exact ⟨hm, hmag,
    mem_bolthausenATSet_and_notMem_bolthausenHighTempSet_of_mem_Ioo hm hmag
      ⟨hβc_lt, by rw [hinv]⟩⟩

end Papers.arxiv_2412_04336
