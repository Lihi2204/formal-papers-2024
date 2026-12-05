module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Ismail Ozkaraca, "The Fibonacci
   Space-Filling Curve", arXiv:2406.05583 (v1), https://arxiv.org/abs/2406.05583v1. Original
   paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05583.Uniqueness

/-!
# Formalization Notes Counterexamples and Repairs (`arXiv:2406.05583v1`)

Machine-checked counterexamples and sharp repairs on the paper's genuine Euclidean tiling and
Fibonacci space-filling curve carriers for the five repairable discrepancies in
`main.tex` (`arXiv:2406.05583v1`):

1. **`main.tex:2318` (Definition of substitution)**: The literal equation
   `supp (μ p) = λ • supp (μ p)` for `λ > 1` is impossible for any nonempty bounded patch in
   `ℝ^n` (`n ≥ 1`) (`erratum_2318_literal_false`); the intended equation `supp (μ p) = λ • supp p`
   is formalized in `EuclideanGeometry.TileSubstitution.support_rule` (`erratum_2318_repair`).
2. **`main.tex:2512` (Endpoint of `e₁⁺` on `p₁ = A₁⁺`)**: `(1, 0)` is not a vertex of
   `supp(p₁) = [0, φ] × [0, φ]` (`erratum_2512_end_not_vertex`); Figure
   `F_fibonacci_substitution_prototiles` (`\FAI`) and Proposition
   `proposition_supertile_decoration` place the endpoint at `(φ, 0)` (`erratum_2512_repair`).
3. **`main.tex:2609`, `main.tex:2759-2766`, and `figure_matrix_rep` (`main.tex:2772-2798`)**:
   Replacing `D₄⁺` by `D₂⁺` in `ω(A₁⁺)` (and swapping `D₂⁺ ↔ D₄⁺`, `D₁⁻ ↔ D₃⁻`, `D₂⁻ ↔ D₄⁻`,
   `D₁⁺ ↔ D₃⁺` in rows `A₁⁺, A₂⁺, A₁⁻, A₂⁻` of `ν` and the `24 × 24` matrix) breaks decoration
   endpoint concatenation (`erratum_2609_D2p_breaks_chaining`, `erratum_2759_nu_table_differs`),
   whereas the TikZ 1-supertiles (`\SFAI`..`\SFDRIV`) and Remark (`main.tex:2716`) satisfy
   endpoint chaining (`omegaChildren_adj_chain`, `omegaMatrix_isPrimitive`).
4. **`main.tex:2955` (Continuity modulus in Theorem `t_fibonacci_sfc`)**: Taking `|x - y| < g_N / 2`
   does not keep `x` and `y` in a single level-`N` subinterval `I^N_i`
   (`erratum_2955_crosses_subdiv`), giving `‖F(x) - F(y)‖ ≤ 2 * h_N` across adjacent tiles rather
   than `< h_N`; requiring `2 * h_N < ε` with `δ = φ^(-2N - 2)` repairs the modulus
   (`t_fibonacci_sfc_modulus`).
5. **`main.tex:2960-2966` (Uniqueness Theorem)**: Uniqueness holds up to `D₄ × ℤ₂` symmetry (not
   pure rotation, since `F_{A₄⁻}` requires diagonal reflection `y = x`:
   `fibonacciCurve_A4m_not_rotation`), and `Proto24` admits two distinct `D₄ × ℤ₂` orbits of
   connected `μ₂`-generated space-filling curves (`fibonacciCurve_A2p_is_connected_sfc`,
   `fibonacciCurve_A2p_not_D4_equiv`), while `ω` itself is uniquely determined on `Proto24`
   (`unique_chaining_on_omegaSubset48`).

## Main declarations

* `Papers.arxiv_2406_05583.erratum_2318_literal_false`,
  `Papers.arxiv_2406_05583.erratum_2318_repair`.
* `Papers.arxiv_2406_05583.erratum_2512_end_not_vertex`,
  `Papers.arxiv_2406_05583.erratum_2512_repair`.
* `Papers.arxiv_2406_05583.erratum_2609_D2p_breaks_chaining`,
  `Papers.arxiv_2406_05583.erratum_2759_nu_table_differs`.
* `Papers.arxiv_2406_05583.erratum_2955_crosses_subdiv`,
  `Papers.arxiv_2406_05583.erratum_2955_repair`.
* `Papers.arxiv_2406_05583.erratum_2960_repair`.
-/

public section

namespace Papers.arxiv_2406_05583

open EuclideanGeometry Metric Set
open scoped Pointwise

/-! ### 1. `main.tex:2318` — Self-scaling typo `supp(μ(p)) = λ · supp(μ(p))` -/

/-- Counterexample to the literal equation `supp(μ(p)) = λ · supp(μ(p))` in `main.tex:2318`:
for any patch `P` in `ℝ^n` (`n ≥ 1`) and any `c > 1`, `P.support ≠ c • P.support` because
`P.support` is bounded and contains a nonzero point. -/
theorem erratum_2318_literal_false {n : ℕ} (hn : 0 < n) {L : Type*} (P : TilePatch n L)
    {c : ℝ} (hc : 1 < c) : P.support ≠ c • P.support := by
  intro heq
  have hpow : ∀ k : ℕ, P.support = (c ^ k) • P.support := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ← ih]
      exact heq
  obtain ⟨e⟩ := P.union_homeomorphClosedBall
  have hcomp : IsCompact P.support := by
    rw [TilePatch.support_def]
    have hcb : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_closedBall 0 1
    have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_iff_compactSpace.mp hcb
    exact isCompact_iff_compactSpace.mpr e.symm.compactSpace
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let i₀ : Fin n := ⟨0, hn⟩
  let u₀ : EuclideanSpace ℝ (Fin n) := 0
  let u₁ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i₀ 1
  have hu₀_mem : u₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    mem_closedBall_self zero_le_one
  have hu₁_mem : u₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_closedBall, dist_zero_right]
    simp [u₁, PiLp.norm_single]
  have hu_ne : (⟨u₀, hu₀_mem⟩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠
      ⟨u₁, hu₁_mem⟩ := by
    intro h
    have h0 := congrArg (fun z ↦ (z.1 : EuclideanSpace ℝ (Fin n)) i₀) h
    simp [u₀, u₁] at h0
  let y₀ := e.symm ⟨u₀, hu₀_mem⟩
  let y₁ := e.symm ⟨u₁, hu₁_mem⟩
  have hy_ne : (y₀ : EuclideanSpace ℝ (Fin n)) ≠ y₁ := fun h ↦
    hu_ne (e.symm.injective (Subtype.ext h))
  have hex_nz : ∃ y ∈ P.support, y ≠ 0 := by
    rw [TilePatch.support_def]
    by_cases h0 : (y₀ : EuclideanSpace ℝ (Fin n)) = 0
    · exact ⟨y₁.1, y₁.2, fun h1 ↦ hy_ne (h0.trans h1.symm)⟩
    · exact ⟨y₀.1, y₀.2, h0⟩
  obtain ⟨y, hy, hy0⟩ := hex_nz
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  obtain ⟨k, hk⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hc)
    (R / ‖y‖ + 1)
  have hmem_y : (c ^ k) • y ∈ P.support := by
    rw [hpow k]
    exact Set.smul_mem_smul_set hy
  have hdist_y : ‖(c ^ k) • y‖ ≤ R := by simpa [dist_eq_norm] using hR hmem_y
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) k)] at hdist_y
  have hle_y : c ^ k ≤ R / ‖y‖ := (le_div_iff₀ hy_pos).mpr hdist_y
  linarith [hk k le_rfl]

/-- Sharp repair for `main.tex:2318`: every `TileSubstitution` satisfies
`(μ.rule p).support = μ.factor • p.support` for all `p ∈ μ.protoset`, realized concretely by
`fibSub1`, `fibSub2`, and `omegaSub`. -/
theorem erratum_2318_repair :
    (∀ p ∈ fibSub1.protoset, (fibSub1.rule p).support = fibSub1.factor • p.support) ∧
    (∀ p ∈ fibSub2.protoset, (fibSub2.rule p).support = fibSub2.factor • p.support) ∧
    (∀ p ∈ omegaSub.protoset, (omegaSub.rule p).support = omegaSub.factor • p.support) :=
  ⟨fibSub1.support_rule, fibSub2.support_rule, omegaSub.support_rule⟩

/-! ### 2. `main.tex:2512` — Endpoint `(1, 0)` vs `(φ, 0)` of `e₁⁺` on `p₁ = A₁⁺` -/

/-- Counterexample to `main.tex:2512`: `(1, 0)` is NOT a vertex of `supp(p₁) = [0, φ] × [0, φ]`. -/
theorem erratum_2512_end_not_vertex :
    pt2 1 0 ∉ rectVertices (fibWidth2G (psiColor .A1p)).toReal
      (fibHeight2G (psiColor .A1p)).toReal := by
  rw [psiColor_def, fibWidth2G_A, fibHeight2G_A, GoldenCoord.toReal_phi, mem_rectVertices_iff]
  push Not
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
  · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp at h0
  · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp only [pt2_apply_zero] at h0
    exact Real.one_lt_goldenRatio.ne h0
  · have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp only [pt2_apply_one] at h1
    exact Real.goldenRatio_pos.ne h1
  · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp at h0

/-- Sharp repair for `main.tex:2512`: `(φ, 0)` is a genuine vertex of `supp(p₁)` and equals
`(protoDecoration .A1p).endPt`. -/
theorem erratum_2512_repair :
    pt2 Real.goldenRatio 0 ∈ rectVertices (fibWidth2G (psiColor .A1p)).toReal
      (fibHeight2G (psiColor .A1p)).toReal ∧
    (protoDecoration .A1p).startPt = pt2 0 0 ∧
    (protoDecoration .A1p).endPt = pt2 Real.goldenRatio 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [psiColor_def, fibWidth2G_A, fibHeight2G_A, GoldenCoord.toReal_phi, mem_rectVertices_iff]
    exact Or.inr (Or.inl rfl)
  · rw [protoDecoration_startPt_eq, protoStartG_def, protoCorners_def, RectCorner.toCoords_def]
    simp
  · rw [protoDecoration_endPt_eq, protoEndG_def, protoCorners_def, RectCorner.toCoords_def,
      psiColor_def, fibWidth2G_A]
    simp

/-! ### 3. `main.tex:2609`, `2759-2766`, and `figure_matrix_rep` (`2772-2798`) — `D₂⁺` vs `D₄⁺` -/

/-- Counterexample to `main.tex:2609`: placing `D₂⁺` at `(φ, φ)` in `ω(A₁⁺)` instead of `D₄⁺`
breaks endpoint concatenation both with `B₁⁺` at `(0, φ)` and with `C₁⁻` at `(φ, 0)`. -/
theorem erratum_2609_D2p_breaks_chaining :
    ((protoEndG .B1p).1 + 0 ≠ (protoStartG .D2p).1 + GoldenCoord.phi ∨
      (protoEndG .B1p).2 + GoldenCoord.phi ≠ (protoStartG .D2p).2 + GoldenCoord.phi) ∧
    ((protoEndG .D2p).1 + GoldenCoord.phi ≠ (protoStartG .C1m).1 + GoldenCoord.phi ∨
      (protoEndG .D2p).2 + GoldenCoord.phi ≠ (protoStartG .C1m).2 + 0) := by
  refine ⟨Or.inl ?_, Or.inr ?_⟩
  · intro h
    have hr := congrArg GoldenCoord.toReal h
    simp [protoEndG_def, protoStartG_def, protoCorners_def, RectCorner.toCoords_def,
      psiColor_def, fibWidth2G_B, fibWidth2G_D] at hr
  · intro h
    have hr := congrArg GoldenCoord.toReal h
    simp [protoEndG_def, protoStartG_def, protoCorners_def, RectCorner.toCoords_def,
      psiColor_def, fibHeight2G_D, fibHeight2G_C] at hr

/-- Explicit comparison between the prose substitution table at `main.tex:2759-2766` and the
TikZ-derived 1D substitution `nuWord`: they agree on `20` of the `24` prototiles and differ only
by the `D₂⁺ ↔ D₄⁺` / `D₁⁻ ↔ D₃⁻` / `D₂⁻ ↔ D₄⁻` / `D₁⁺ ↔ D₃⁺` swaps on `{A₁⁺, A₂⁺, A₁⁻, A₂⁻}`. -/
theorem erratum_2759_nu_table_differs :
    nuWord .A1p = [.A4m, .B1p, .D4p, .C1m] ∧
    nuWord .A1p ≠ [.A4m, .B1p, .D2p, .C1m] ∧
    nuWord .A2p = [.C1p, .A3p, .B1p, .D3m] ∧
    nuWord .A2p ≠ [.C1p, .A3p, .B1p, .D1m] ∧
    nuWord .A1m = [.C1p, .D4m, .B1m, .A4p] ∧
    nuWord .A1m ≠ [.C1p, .D2m, .B1m, .A4p] ∧
    nuWord .A2m = [.D3p, .B1m, .A3m, .C1m] ∧
    nuWord .A2m ≠ [.D1p, .B1m, .A3m, .C1m] := by
  refine ⟨nuWord_eq .A1p, ?_, nuWord_eq .A2p, ?_, nuWord_eq .A1m, ?_, nuWord_eq .A2m, ?_⟩ <;>
    (simp only [nuWord_eq]; decide)

/-! ### 4. `main.tex:2955` — Level-`N` interval boundary crossing under `|x - y| < g_N / 2` -/

/-- Counterexample to the single-interval containment step in `main.tex:2955`: for `N = 1`, the
maximum subinterval length is `g₁ = φ⁻²`, yet `x = φ⁻² - φ⁻⁵` and `y = φ⁻² + φ⁻⁵` satisfy
`|x - y| < g₁ / 2` while lying in distinct level-`1` intervals (`I¹₁` and `I¹₂`). -/
theorem erratum_2955_crosses_subdiv :
    let g₁ := (Real.goldenRatio⁻¹) ^ 2
    let x := g₁ - (Real.goldenRatio⁻¹) ^ 5
    let y := g₁ + (Real.goldenRatio⁻¹) ^ 5
    (∀ i (hi : i < (omegaList 1 .A1p).length), tileArea .A1p 1 i hi ≤ g₁) ∧
    |x - y| < g₁ / 2 ∧
    x ∈ scaledInterval .A1p 1 0 ∧
    y ∈ scaledInterval .A1p 1 1 ∧
    ¬ (∃ i, x ∈ scaledInterval .A1p 1 i ∧ y ∈ scaledInterval .A1p 1 i) := by
  intro g₁ x y
  have hphi := Real.goldenRatio_pos
  have hsqrt5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hphi_gt : (3 : ℝ) / 2 < Real.goldenRatio := by
    rw [Real.goldenRatio]
    linarith
  have h2 : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
    calc Real.goldenRatio ^ 3 = Real.goldenRatio ^ 2 * Real.goldenRatio := by ring
      _ = (Real.goldenRatio + 1) * Real.goldenRatio := by rw [h2]
      _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
      _ = 2 * Real.goldenRatio + 1 := by rw [h2]; ring
  have hgt3 : (4 : ℝ) < Real.goldenRatio ^ 3 := by linarith
  have hinv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr hphi
  have hinv5_pos : 0 < (Real.goldenRatio⁻¹) ^ 5 := pow_pos hinv_pos 5
  have hinv4_pos : 0 < (Real.goldenRatio⁻¹) ^ 4 := pow_pos hinv_pos 4
  have hinv5_lt4 : (Real.goldenRatio⁻¹) ^ 5 < (Real.goldenRatio⁻¹) ^ 4 := by
    rw [show (Real.goldenRatio⁻¹) ^ 5 = Real.goldenRatio⁻¹ * (Real.goldenRatio⁻¹) ^ 4 by ring]
    exact mul_lt_of_lt_one_left hinv4_pos inv_goldenRatio_lt_one
  have hlen4 : (omegaList 1 .A1p).length = 4 := by
    rw [omegaList_length_A rfl]; norm_num
  have hadd0 (z : GoldenCoord) : z + 0 = z := GoldenCoord.toReal_injective (by simp)
  have hlist1 : omegaList 1 .A1p =
      [(.A4m, 0, 0), (.B1p, 0, GoldenCoord.phi),
       (.D4p, GoldenCoord.phi, GoldenCoord.phi), (.C1m, GoldenCoord.phi, 0)] := by
    simp only [omegaList_succ, omegaList_zero, omegaChildren_def, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, GoldenCoord.mulPhiPow_zero,
      List.cons_append, List.nil_append, hadd0]
  have hsub0 : subdivPt .A1p 1 0 = 0 := subdivPt_zero .A1p 1
  have hsub1 : subdivPt .A1p 1 1 = g₁ := by
    rw [subdivPt_def, hlist1]
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, psiColor_def, fibArea_A]
    have hne2 : Real.goldenRatio ^ 2 ≠ 0 := pow_ne_zero 2 hphi.ne'
    rw [show Real.goldenRatio ^ 2 * Real.goldenRatio ^ (2 * 1) =
      Real.goldenRatio ^ 2 * Real.goldenRatio ^ 2 by ring, div_mul_cancel_left₀ hne2, ← inv_pow]
  have hsub2_ge : g₁ + (Real.goldenRatio⁻¹) ^ 4 ≤ subdivPt .A1p 1 2 := by
    rw [subdivPt_succ .A1p 1 1 (by omega), hsub1]
    linarith [tileArea_ge_of_A (p := .A1p) rfl 1 1 (by omega)]
  refine ⟨fun i hi ↦ tileArea_le_of_A (p := .A1p) rfl 1 i hi, ?_, ?_, ?_, ?_⟩
  · have hdiff : |x - y| = 2 * (Real.goldenRatio⁻¹) ^ 5 := by
      rw [show x - y = -(2 * (Real.goldenRatio⁻¹) ^ 5) by ring, abs_neg,
        abs_of_pos (by linarith)]
    rw [hdiff]
    have h4inv : 4 * (Real.goldenRatio⁻¹) ^ 3 < 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos hphi 3)]
      exact hgt3
    have hg2 : 0 < g₁ := pow_pos hinv_pos 2
    calc 2 * (Real.goldenRatio⁻¹) ^ 5
        = ((4 * (Real.goldenRatio⁻¹) ^ 3) * g₁) / 2 := by dsimp [g₁]; ring
      _ < (1 * g₁) / 2 := by nlinarith
      _ = g₁ / 2 := by ring
  · rw [mem_scaledInterval_iff, hsub0, hsub1]
    refine ⟨?_, by linarith⟩
    have h4_le2 : (Real.goldenRatio⁻¹) ^ 4 ≤ g₁ := by
      have hinv2_lt1 : (Real.goldenRatio⁻¹) ^ 2 < 1 := by
        rw [inv_pow, inv_lt_one_iff₀]
        exact Or.inr (by linarith)
      calc (Real.goldenRatio⁻¹) ^ 4 = (Real.goldenRatio⁻¹) ^ 2 * g₁ := by dsimp [g₁]; ring
        _ ≤ 1 * g₁ := mul_le_mul_of_nonneg_right hinv2_lt1.le (pow_nonneg hinv_pos.le 2)
        _ = g₁ := one_mul g₁
    linarith
  · rw [mem_scaledInterval_iff, hsub1]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨i, hxi, hyi⟩
    rw [mem_scaledInterval_iff] at hxi hyi
    rcases lt_trichotomy i 1 with hi0 | rfl | hi2
    · have hi_eq : i = 0 := by omega
      subst hi_eq
      rw [hsub1] at hxi
      linarith [hxi.2]
    · rw [hsub1] at hyi
      linarith [hyi.1]
    · have hle : subdivPt .A1p 1 1 ≤ subdivPt .A1p 1 i := by
        by_cases hi4 : i ≤ 4
        · exact subdivPt_mono .A1p 1 (by omega) (by omega)
        · have htake : (omegaList 1 .A1p).take i = omegaList 1 .A1p :=
            List.take_of_length_le (by omega)
          have h1_eq : subdivPt .A1p 1 i = 1 := by
            rw [subdivPt_def, htake, ← List.take_length (l := omegaList 1 .A1p),
              ← subdivPt_def, subdivPt_length]
          rw [h1_eq, hsub1]
          exact pow_le_one₀ hinv_pos.le inv_goldenRatio_lt_one.le
      rw [hsub1] at hle
      linarith [hxi.1]

/-- Sharp repair for `main.tex:2955`: replacing `h_N < ε` by `2 * h_N < ε` with
`δ = φ^(-2N - 2)` yields `dist (fibCurve x) (fibCurve y) < ε` for all `x, y ∈ [0, 1]` with
`|x - y| < δ`. -/
theorem erratum_2955_repair {N : ℕ} {ε : ℝ}
    (hε : 2 * (Real.sqrt 2 * (Real.goldenRatio⁻¹) ^ N) < ε)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxy : |x - y| < (Real.goldenRatio⁻¹) ^ (2 * N + 2)) :
    dist (fibCurve x) (fibCurve y) < ε := by
  rw [fibCurve_def, fibCurve_def]
  exact t_fibonacci_sfc_modulus rfl hε hx hy hxy

/-! ### 5. `main.tex:2960-2966` — Sharp uniqueness classification -/

/-- Sharp uniqueness repair (`main.tex:2960-2966`): `F_{A₄⁻}` is reflection-equivalent (not
pure-rotation-equivalent) to `fibCurve`, while `fibonacciCurve .A2p` is a distinct connected
`μ₂`-generated space-filling curve separated from `fibCurve` under all `16` symmetries of
`D₄ × ℤ₂`. -/
theorem erratum_2960_repair :
    (∀ (g : SquareSym) (rev : Bool), g.isRotation = true →
      ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1,
        fibonacciCurve .A4m t = g.apply (fibCurve (if rev then 1 - t else t)))) ∧
    (∀ (g : SquareSym) (rev : Bool),
      ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1,
        fibonacciCurve .A2p t = g.apply (fibCurve (if rev then 1 - t else t)))) := by
  have h1 := fibonacciCurve_A4m_not_rotation.2
  have h2 := fibonacciCurve_A2p_not_D4_equiv
  exact ⟨h1, h2⟩

end Papers.arxiv_2406_05583
