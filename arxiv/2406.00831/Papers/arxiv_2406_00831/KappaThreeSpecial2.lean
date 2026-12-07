module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.KappaThreeSpecial1
public import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Zero-Neutral Special Case for $\kappa = 3$ (Theorem 4.6(2))

This module formalizes part `(2)` of Theorem 4.6 ($p_0 = 0$) and
Corollary 1 of `arXiv:2406.00831v2`:

1. Defines the one-dimensional maps $a(x) = G(p_{-1} - p_{-1} x)$ (`kappa3a`) and
   $b(x) = G(1 - p_1 x)$ (`kappa3b`), and proves the exact fixed-point equivalences of
   Theorem 4.6 part `(2)` (`thm_kappa3_special_part2_iff`):
   $d_{1,1} = 0 \iff d_{2,2} = 0 \iff b^{[2]} \circ a^{[2]}$ has a unique fixed point in $[0, 1]$,
   and $d_{1,2} = 0 \iff d_{2,1} = 0 \iff b \circ a^{[2]} \circ b$ has a unique fixed point in
   $[0, 1]$.
2. Proves the sharp repaired 4-step contraction criterion (`thm_kappa3_special_part2_repaired`):
   $p_{-1}^2 (1 - p_{-1})^2 G'(1) G'(p_{-1}) G'[1 - (1 - p_{-1})G(p_{-1})]
   G'[p_{-1}\{1 - G(p_{-1})\}] < 1$ in $[0, \infty]$ (`pgfDerivENNReal`) $\implies d_{i,j} = 0$ for
   all $i, j \in \{1, 2\}$, without assuming differentiability at $1$.
3. Deduces Corollary 1 (`cor_1`) verbatim as stated in the paper: when
   $\kappa = 3$, $p_0 = 0$, and $\chi$ is either `Measure.dirac 2` or
   `ProbabilityTheory.poissonMeasure 2`, $d_{i,j} = 0$ for all $(i, j) \in \{1, 2\}^2$.

The genuine-carrier counterexample refuting the printed derivative condition of
Theorem 4.6 part `(2)` is proved in
`Papers.arxiv_2406_00831.KappaThreeSpecialCounterexample`.

## Main declarations

- `Papers.arxiv_2406_00831.kappa3a`, `Papers.arxiv_2406_00831.kappa3b`
- `Papers.arxiv_2406_00831.thm_kappa3_special_part2_iff`
- `Papers.arxiv_2406_00831.thm_kappa3_special_part2_repaired`
- `Papers.arxiv_2406_00831.thm_kappa3_special`
- `Papers.arxiv_2406_00831.cor_1` (Corollary 1)

## Source correspondence

- `arXiv:2406.00831v2` §4 (Theorem 4.6 part 2, Corollary 1)
  and §6.7.4–§6.8.

## Formalization Notes

See `README.md#formalization-notes` and
`Papers.arxiv_2406_00831.thm_kappa3_special_part2_counterexample` regarding the derivative bound
in Theorem 4.6 part `(2)` (Eq. (6.89)).
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Auxiliary scalar maps `kappa3a` and `kappa3b` and fixed-point equivalences -/

section Part2Equivalences

/-- Scalar map $a(x) = G(p_{-1} - p_{-1} x)$ from Theorem 4.6 part `(2)`. -/
def kappa3a (χ : Measure ℕ) (pm1 x : ℝ) : ℝ :=
  TauCeti.Probability.pgf id χ (pm1 - pm1 * x)

/-- Definitional unfolding of `kappa3a`. -/
theorem kappa3a_def (χ : Measure ℕ) (pm1 : ℝ) :
    kappa3a χ pm1 = fun x ↦ TauCeti.Probability.pgf id χ (pm1 - pm1 * x) := by rfl

/-- Pointwise evaluation of `kappa3a`. -/
@[simp, grind =]
theorem kappa3a_apply (χ : Measure ℕ) (pm1 x : ℝ) :
    kappa3a χ pm1 x = TauCeti.Probability.pgf id χ (pm1 - pm1 * x) := by rfl

/-- Scalar map $b(x) = G(1 - p_1 x)$ from Theorem 4.6 part `(2)`. -/
def kappa3b (χ : Measure ℕ) (p1 x : ℝ) : ℝ :=
  TauCeti.Probability.pgf id χ (1 - p1 * x)

/-- Definitional unfolding of `kappa3b`. -/
theorem kappa3b_def (χ : Measure ℕ) (p1 : ℝ) :
    kappa3b χ p1 = fun x ↦ TauCeti.Probability.pgf id χ (1 - p1 * x) := by rfl

/-- Pointwise evaluation of `kappa3b`. -/
@[simp, grind =]
theorem kappa3b_apply (χ : Measure ℕ) (p1 x : ℝ) :
    kappa3b χ p1 x = TauCeti.Probability.pgf id χ (1 - p1 * x) := by rfl

/-- `kappa3a χ pm1` maps `[0, 1]` into `[0, 1]` when `0 ≤ pm1 ≤ 1`. -/
theorem kappa3a_mapsTo (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 : ℝ}
    (hpm1_0 : 0 ≤ pm1) (hpm1_1 : pm1 ≤ 1) :
    MapsTo (kappa3a χ pm1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun _ hx ↦
  mapsTo_pgf_Icc χ ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩

/-- `kappa3b χ p1` maps `[0, 1]` into `[0, 1]` when `0 ≤ p1 ≤ 1`. -/
theorem kappa3b_mapsTo (χ : Measure ℕ) [IsProbabilityMeasure χ] {p1 : ℝ}
    (hp1_0 : 0 ≤ p1) (hp1_1 : p1 ≤ 1) :
    MapsTo (kappa3b χ p1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun _ hx ↦
  mapsTo_pgf_Icc χ ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩

/-- `kappa3a χ pm1` is continuous on `[0, 1]` when `0 ≤ pm1 ≤ 1`. -/
theorem kappa3a_continuousOn (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 : ℝ}
    (hpm1_0 : 0 ≤ pm1) (hpm1_1 : pm1 ≤ 1) :
    ContinuousOn (kappa3a χ pm1) (Icc (0 : ℝ) 1) := by
  refine (continuousOn_pgf_Icc χ).comp (continuousOn_const.sub (continuousOn_const.mul
    continuousOn_id)) fun x hx ↦ ?_
  exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩

/-- `kappa3b χ p1` is continuous on `[0, 1]` when `0 ≤ p1 ≤ 1`. -/
theorem kappa3b_continuousOn (χ : Measure ℕ) [IsProbabilityMeasure χ] {p1 : ℝ}
    (hp1_0 : 0 ≤ p1) (hp1_1 : p1 ≤ 1) :
    ContinuousOn (kappa3b χ p1) (Icc (0 : ℝ) 1) := by
  refine (continuousOn_pgf_Icc χ).comp (continuousOn_const.sub (continuousOn_const.mul
    continuousOn_id)) fun x hx ↦ ?_
  exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩

private lemma matH_p0_zero_entries (χ : Measure ℕ) {pm1 p1 : ℝ} (hsum : pm1 + p1 = 1)
    (X : Matrix (Fin 2) (Fin 2) ℝ) :
    matH χ pm1 0 p1 (κ := 3) X 0 0 = kappa3b χ p1 (kappa3b χ p1 (X 1 1)) ∧
    matH χ pm1 0 p1 (κ := 3) X 0 1 = kappa3b χ p1 (kappa3a χ pm1 (X 1 0)) ∧
    matH χ pm1 0 p1 (κ := 3) X 1 0 = kappa3a χ pm1 (kappa3b χ p1 (X 0 1)) ∧
    matH χ pm1 0 p1 (κ := 3) X 1 1 = kappa3a χ pm1 (kappa3a χ pm1 (X 0 0)) := by
  have hs0 : pm1 + 0 + p1 = 1 := by linarith
  have hg : ∀ Y : Matrix (Fin 2) (Fin 2) ℝ,
      matG χ pm1 0 p1 (κ := 3) Y 0 0 = kappa3b χ p1 (Y 0 1) ∧
      matG χ pm1 0 p1 (κ := 3) Y 0 1 = kappa3b χ p1 (Y 1 1) ∧
      matG χ pm1 0 p1 (κ := 3) Y 1 0 = kappa3a χ pm1 (Y 0 0) ∧
      matG χ pm1 0 p1 (κ := 3) Y 1 1 = kappa3a χ pm1 (Y 1 0) := fun Y ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [matG_entry_eq_kappa3f χ hs0]; simp [kappa3f1_def]
    · rw [matG_entry_eq_kappa3f χ hs0]; simp [kappa3f1_def]
    · rw [matG_entry_eq_kappa3f χ hs0]; simp [kappa3f2_def]
    · rw [matG_entry_eq_kappa3f χ hs0]; simp [kappa3f2_def]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := matG χ pm1 0 p1 (κ := 3) X
  obtain ⟨hY00, hY01, hY10, hY11⟩ :
      Y 0 0 = kappa3b χ p1 (X 0 1) ∧ Y 0 1 = kappa3b χ p1 (X 1 1) ∧
      Y 1 0 = kappa3a χ pm1 (X 0 0) ∧ Y 1 1 = kappa3a χ pm1 (X 1 0) := hg X
  obtain ⟨hZ00, hZ01, hZ10, hZ11⟩ := hg Y
  rw [matH_def]
  change (matG χ pm1 0 p1 (κ := 3) Y) 0 0 = _ ∧ (matG χ pm1 0 p1 (κ := 3) Y) 0 1 = _ ∧
    (matG χ pm1 0 p1 (κ := 3) Y) 1 0 = _ ∧ (matG χ pm1 0 p1 (κ := 3) Y) 1 1 = _
  rw [hZ00, hZ01, hZ10, hZ11, hY01, hY11, hY00, hY10]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Exact fixed-point equivalences of Theorem 4.6 part (2)**: when
$\kappa = 3$ and $p_0 = 0$ ($p_{-1} + p_1 = 1$),
- $d_{1,1} = 0 \iff d_{2,2} = 0 \iff b^{[2]} \circ a^{[2]}$ has a unique fixed point in $[0, 1]$;
- $d_{1,2} = 0 \iff d_{2,1} = 0 \iff b \circ a^{[2]} \circ b$ has a unique fixed point in
  $[0, 1]$. -/
theorem thm_kappa3_special_part2_iff (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp1 : 0 ≤ p1) (hsum : pm1 + p1 = 1) :
    (drawProb χ pm1 0 p1 3 1 1 = 0 ↔ drawProb χ pm1 0 p1 3 2 2 = 0) ∧
    (drawProb χ pm1 0 p1 3 1 1 = 0 ↔
      ∃! x ∈ Icc (0 : ℝ) 1, ((kappa3b χ p1)^[2] ∘ (kappa3a χ pm1)^[2]) x = x) ∧
    (drawProb χ pm1 0 p1 3 1 2 = 0 ↔ drawProb χ pm1 0 p1 3 2 1 = 0) ∧
    (drawProb χ pm1 0 p1 3 1 2 = 0 ↔
      ∃! x ∈ Icc (0 : ℝ) 1, (kappa3b χ p1 ∘ (kappa3a χ pm1)^[2] ∘ kappa3b χ p1) x = x) := by
  have hs0 : pm1 + 0 + p1 = 1 := by linarith
  have hpm1_1 : pm1 ≤ 1 := by linarith
  have hp1_1 : p1 ≤ 1 := by linarith
  obtain ⟨⟨hLS, hLfix, hJWS, hJWfix⟩, hbounds, _, _⟩ := thm_1 χ hpm1 le_rfl hp1 hs0 3
  let L := matL χ pm1 0 p1 3
  let U := matJ 3 - matW χ pm1 0 p1 3
  have hL_ent := matH_p0_zero_entries χ hsum L
  have hU_ent := matH_p0_zero_entries χ hsum U
  have hL00 : L 0 0 = kappa3b χ p1 (kappa3b χ p1 (L 1 1)) := by
    simpa [L] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hLfix).symm.trans hL_ent.1
  have hL01 : L 0 1 = kappa3b χ p1 (kappa3a χ pm1 (L 1 0)) := by
    simpa [L] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hLfix).symm.trans
      hL_ent.2.1
  have hL10 : L 1 0 = kappa3a χ pm1 (kappa3b χ p1 (L 0 1)) := by
    simpa [L] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hLfix).symm.trans
      hL_ent.2.2.1
  have hL11 : L 1 1 = kappa3a χ pm1 (kappa3a χ pm1 (L 0 0)) := by
    simpa [L] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hLfix).symm.trans
      hL_ent.2.2.2
  have hU00 : U 0 0 = kappa3b χ p1 (kappa3b χ p1 (U 1 1)) := by
    simpa [U] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hJWfix).symm.trans hU_ent.1
  have hU01 : U 0 1 = kappa3b χ p1 (kappa3a χ pm1 (U 1 0)) := by
    simpa [U] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hJWfix).symm.trans
      hU_ent.2.1
  have hU10 : U 1 0 = kappa3a χ pm1 (kappa3b χ p1 (U 0 1)) := by
    simpa [U] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hJWfix).symm.trans
      hU_ent.2.2.1
  have hU11 : U 1 1 = kappa3a χ pm1 (kappa3a χ pm1 (U 0 0)) := by
    simpa [U] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hJWfix).symm.trans
      hU_ent.2.2.2
  have hd_entry : ∀ i j : Fin 2,
      drawProb χ pm1 0 p1 3 (i.1 + 1) (j.1 + 1) = 0 ↔ L i j = U i j := fun i j ↦ by
    rw [drawProb_eq_zero_iff χ hpm1 le_rfl hp1 hs0]
    simp [L, U]
  have hd11 := hd_entry 0 0; have hd12 := hd_entry 0 1
  have hd21 := hd_entry 1 0; have hd22 := hd_entry 1 1
  simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd] at hd11 hd12 hd21 hd22
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd11, hd22]
    exact ⟨fun h ↦ by rw [hL11, hU11, h], fun h ↦ by rw [hL00, hU00, h]⟩
  · rw [hd11]
    have hL00_fix : ((kappa3b χ p1)^[2] ∘ (kappa3a χ pm1)^[2]) (L 0 0) = L 0 0 := by
      simp only [Function.comp_apply, Function.iterate_succ, Function.iterate_zero, id_eq]
      rw [← hL11, ← hL00]
    have hU00_fix : ((kappa3b χ p1)^[2] ∘ (kappa3a χ pm1)^[2]) (U 0 0) = U 0 0 := by
      simp only [Function.comp_apply, Function.iterate_succ, Function.iterate_zero, id_eq]
      rw [← hU11, ← hU00]
    constructor
    · intro hLU
      refine ⟨L 0 0, ⟨hLS 0 0, hL00_fix⟩, fun x ⟨hx_mem, hx_fix⟩ ↦ ?_⟩
      let X : Matrix (Fin 2) (Fin 2) ℝ :=
        !![x, L 0 1; L 1 0, kappa3a χ pm1 (kappa3a χ pm1 x)]
      have hXS : X ∈ matS 3 := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp only [X, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        · exact hx_mem
        · exact hLS 0 1
        · exact hLS 1 0
        · exact kappa3a_mapsTo χ hpm1 hpm1_1 (kappa3a_mapsTo χ hpm1 hpm1_1 hx_mem)
      have hXfix : matH χ pm1 0 p1 (κ := 3) X = X := by
        obtain ⟨e00, e01, e10, e11⟩ := matH_p0_zero_entries χ hsum X
        ext i j
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
        · rw [e00]; simpa [X, Function.comp_apply, Function.iterate_succ] using hx_fix
        · rw [e01]; simpa [X] using hL01.symm
        · rw [e10]; simpa [X] using hL10.symm
        · rw [e11]; simp [X]
      obtain ⟨hle1, hle2⟩ := hbounds X hXS hXfix
      have h1 : L 0 0 ≤ x := hle1 0 0
      have h2 : x ≤ U 0 0 := hle2 0 0
      linarith
    · rintro ⟨x₀, _, huniq⟩
      exact (huniq (L 0 0) ⟨hLS 0 0, hL00_fix⟩).trans (huniq (U 0 0) ⟨hJWS 0 0, hU00_fix⟩).symm
  · rw [hd12, hd21]
    exact ⟨fun h ↦ by rw [hL10, hU10, h], fun h ↦ by rw [hL01, hU01, h]⟩
  · rw [hd12]
    have hL01_fix : (kappa3b χ p1 ∘ (kappa3a χ pm1)^[2] ∘ kappa3b χ p1) (L 0 1) = L 0 1 := by
      simp only [Function.comp_apply, Function.iterate_succ, Function.iterate_zero, id_eq]
      rw [← hL10, ← hL01]
    have hU01_fix : (kappa3b χ p1 ∘ (kappa3a χ pm1)^[2] ∘ kappa3b χ p1) (U 0 1) = U 0 1 := by
      simp only [Function.comp_apply, Function.iterate_succ, Function.iterate_zero, id_eq]
      rw [← hU10, ← hU01]
    constructor
    · intro hLU
      refine ⟨L 0 1, ⟨hLS 0 1, hL01_fix⟩, fun x ⟨hx_mem, hx_fix⟩ ↦ ?_⟩
      let X : Matrix (Fin 2) (Fin 2) ℝ :=
        !![L 0 0, x; kappa3a χ pm1 (kappa3b χ p1 x), L 1 1]
      have hXS : X ∈ matS 3 := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp only [X, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        · exact hLS 0 0
        · exact hx_mem
        · exact kappa3a_mapsTo χ hpm1 hpm1_1 (kappa3b_mapsTo χ hp1 hp1_1 hx_mem)
        · exact hLS 1 1
      have hXfix : matH χ pm1 0 p1 (κ := 3) X = X := by
        obtain ⟨e00, e01, e10, e11⟩ := matH_p0_zero_entries χ hsum X
        ext i j
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
        · rw [e00]; simpa [X] using hL00.symm
        · rw [e01]; simpa [X, Function.comp_apply, Function.iterate_succ] using hx_fix
        · rw [e10]; simp [X]
        · rw [e11]; simpa [X] using hL11.symm
      obtain ⟨hle1, hle2⟩ := hbounds X hXS hXfix
      have h1 : L 0 1 ≤ x := hle1 0 1
      have h2 : x ≤ U 0 1 := hle2 0 1
      linarith
    · rintro ⟨x₀, _, huniq⟩
      exact (huniq (L 0 1) ⟨hLS 0 1, hL01_fix⟩).trans (huniq (U 0 1) ⟨hJWS 0 1, hU01_fix⟩).symm

end Part2Equivalences

/-! ### 2. Repaired 4-step contraction and Corollary 1 -/

section RepairedAndCorollary

/-- **Sharp repaired sufficient condition for Theorem 4.6 part `(2)`**:
when $\kappa = 3$, $p_0 = 0$ ($p_{-1} + p_1 = 1$), and
$$p_{-1}^2 (1 - p_{-1})^2 G'(1) G'(p_{-1}) G'[1 - (1 - p_{-1})G(p_{-1})]
  G'[p_{-1}\{1 - G(p_{-1})\}] < 1$$
in $[0, \infty]$ (`pgfDerivENNReal`), both $b^{[2]} \circ a^{[2]}$ and $b \circ a^{[2]} \circ b$
have unique fixed points in $[0, 1]$, and `drawProb χ pm1 0 p1 3 i j = 0` for all
$1 \le i < 3$, $1 \le j < 3$. -/
theorem thm_kappa3_special_part2_repaired (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp1 : 0 ≤ p1) (hsum : pm1 + p1 = 1)
    (hcond :
      let G := TauCeti.Probability.pgf id χ
      let G' := pgfDerivENNReal χ
      (ENNReal.ofReal pm1) ^ 2 * (ENNReal.ofReal (1 - pm1)) ^ 2 * G' 1 * G' pm1 *
        G' (1 - (1 - pm1) * G pm1) * G' (pm1 * (1 - G pm1)) < 1) :
    (∃! x ∈ Icc (0 : ℝ) 1, ((kappa3b χ p1)^[2] ∘ (kappa3a χ pm1)^[2]) x = x) ∧
    (∃! x ∈ Icc (0 : ℝ) 1, (kappa3b χ p1 ∘ (kappa3a χ pm1)^[2] ∘ kappa3b χ p1) x = x) ∧
    (∀ i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 → drawProb χ pm1 0 p1 3 i j = 0) := by
  let G := TauCeti.Probability.pgf id χ
  let G' := pgfDerivENNReal χ
  have hp1_eq : p1 = 1 - pm1 := by linarith
  have hpm1_1 : pm1 ≤ 1 := by linarith
  have hp1_1 : p1 ≤ 1 := by linarith
  have hg_mem : G pm1 ∈ Icc (0 : ℝ) 1 := mapsTo_pgf_Icc χ ⟨hpm1, hpm1_1⟩
  have ha_m := kappa3a_mapsTo χ hpm1 hpm1_1
  have hb_m := kappa3b_mapsTo χ hp1 hp1_1
  have hb_lb : ∀ u ∈ Icc (0 : ℝ) 1, G pm1 ≤ kappa3b χ p1 u := fun u hu ↦
    monotoneOn_pgf_Icc χ ⟨hpm1, hpm1_1⟩ ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
      (by nlinarith [hu.2])
  have hlip : ∀ x ∈ Icc (G pm1) 1, ∀ y ∈ Icc (G pm1) 1,
      ENNReal.ofReal |((kappa3b χ p1)^[2] ∘ (kappa3a χ pm1)^[2]) x -
          ((kappa3b χ p1)^[2] ∘ (kappa3a χ pm1)^[2]) y| ≤
        ((ENNReal.ofReal pm1) ^ 2 * (ENNReal.ofReal (1 - pm1)) ^ 2 * G' 1 * G' pm1 *
          G' (1 - (1 - pm1) * G pm1) * G' (pm1 * (1 - G pm1))) * ENNReal.ofReal |x - y| := by
    intro x hx y hy
    have hx0 : x ∈ Icc (0 : ℝ) 1 := ⟨hg_mem.1.trans hx.1, hx.2⟩
    have hy0 : y ∈ Icc (0 : ℝ) 1 := ⟨hg_mem.1.trans hy.1, hy.2⟩
    let x1 := kappa3a χ pm1 x; let y1 := kappa3a χ pm1 y
    let x2 := kappa3a χ pm1 x1; let y2 := kappa3a χ pm1 y1
    let x3 := kappa3b χ p1 x2; let y3 := kappa3b χ p1 y2
    have hx1 : x1 ∈ Icc (0 : ℝ) 1 := ha_m hx0
    have hy1 : y1 ∈ Icc (0 : ℝ) 1 := ha_m hy0
    have hx2 : x2 ∈ Icc (0 : ℝ) 1 := ha_m hx1
    have hy2 : y2 ∈ Icc (0 : ℝ) 1 := ha_m hy1
    have hx3 : x3 ∈ Icc (G pm1) 1 := ⟨hb_lb x2 hx2, (hb_m hx2).2⟩
    have hy3 : y3 ∈ Icc (G pm1) 1 := ⟨hb_lb y2 hy2, (hb_m hy2).2⟩
    have s1 : ENNReal.ofReal |x1 - y1| ≤
        G' (pm1 * (1 - G pm1)) * ENNReal.ofReal pm1 * ENNReal.ofReal |x - y| := by
      have hsub := ennreal_abs_pgf_sub_le χ (a := 0) (b := pm1 * (1 - G pm1))
        (u := pm1 - pm1 * x) (v := pm1 - pm1 * y)
        le_rfl (by nlinarith [hg_mem.1, hg_mem.2])
        ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩ ⟨by nlinarith [hy.2], by nlinarith [hy.1]⟩
      have heq : |pm1 - pm1 * x - (pm1 - pm1 * y)| = pm1 * |x - y| := by
        rw [show pm1 - pm1 * x - (pm1 - pm1 * y) = -pm1 * (x - y) by ring, abs_mul, abs_neg,
          abs_of_nonneg hpm1]
      simpa only [x1, y1, kappa3a_apply, heq, ENNReal.ofReal_mul hpm1, mul_assoc] using hsub
    have s2 : ENNReal.ofReal |x2 - y2| ≤
        G' pm1 * ENNReal.ofReal pm1 * ENNReal.ofReal |x1 - y1| := by
      have hsub := ennreal_abs_pgf_sub_le χ (a := 0) (b := pm1)
        (u := pm1 - pm1 * x1) (v := pm1 - pm1 * y1)
        le_rfl hpm1_1 ⟨by nlinarith [hx1.2], by nlinarith [hx1.1]⟩
        ⟨by nlinarith [hy1.2], by nlinarith [hy1.1]⟩
      have heq : |pm1 - pm1 * x1 - (pm1 - pm1 * y1)| = pm1 * |x1 - y1| := by
        rw [show pm1 - pm1 * x1 - (pm1 - pm1 * y1) = -pm1 * (x1 - y1) by ring, abs_mul, abs_neg,
          abs_of_nonneg hpm1]
      simpa only [x2, y2, kappa3a_apply, heq, ENNReal.ofReal_mul hpm1, mul_assoc] using hsub
    have s3 : ENNReal.ofReal |x3 - y3| ≤
        G' 1 * ENNReal.ofReal (1 - pm1) * ENNReal.ofReal |x2 - y2| := by
      have hsub := ennreal_abs_pgf_sub_le χ (a := 0) (b := 1)
        (u := 1 - p1 * x2) (v := 1 - p1 * y2)
        le_rfl le_rfl ⟨by nlinarith [hx2.2], by nlinarith [hx2.1]⟩
        ⟨by nlinarith [hy2.2], by nlinarith [hy2.1]⟩
      have heq : |1 - p1 * x2 - (1 - p1 * y2)| = (1 - pm1) * |x2 - y2| := by
        rw [show 1 - p1 * x2 - (1 - p1 * y2) = -p1 * (x2 - y2) by ring, abs_mul, abs_neg,
          abs_of_nonneg hp1, hp1_eq]
      simpa only [x3, y3, kappa3b_apply, heq, ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - pm1),
        mul_assoc] using hsub
    have s4 : ENNReal.ofReal |kappa3b χ p1 x3 - kappa3b χ p1 y3| ≤
        G' (1 - (1 - pm1) * G pm1) * ENNReal.ofReal (1 - pm1) * ENNReal.ofReal |x3 - y3| := by
      have hpx3 : (1 - pm1) * G pm1 ≤ p1 * x3 :=
        hp1_eq ▸ mul_le_mul_of_nonneg_left hx3.1 hp1
      have hpy3 : (1 - pm1) * G pm1 ≤ p1 * y3 :=
        hp1_eq ▸ mul_le_mul_of_nonneg_left hy3.1 hp1
      have hsub := ennreal_abs_pgf_sub_le χ (a := 0) (b := 1 - (1 - pm1) * G pm1)
        (u := 1 - p1 * x3) (v := 1 - p1 * y3)
        le_rfl (by nlinarith [hg_mem.1])
        ⟨by nlinarith [hx3.2], by linarith⟩ ⟨by nlinarith [hy3.2], by linarith⟩
      have heq : |1 - p1 * x3 - (1 - p1 * y3)| = (1 - pm1) * |x3 - y3| := by
        rw [show 1 - p1 * x3 - (1 - p1 * y3) = -p1 * (x3 - y3) by ring, abs_mul, abs_neg,
          abs_of_nonneg hp1, hp1_eq]
      simpa only [kappa3b_apply, heq, ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - pm1),
        mul_assoc] using hsub
    have c12 : ENNReal.ofReal |x2 - y2| ≤ (G' pm1 * ENNReal.ofReal pm1) *
        (G' (pm1 * (1 - G pm1)) * ENNReal.ofReal pm1 * ENNReal.ofReal |x - y|) :=
      s2.trans (mul_le_mul_of_nonneg_left s1 zero_le)
    have c123 : ENNReal.ofReal |x3 - y3| ≤ (G' 1 * ENNReal.ofReal (1 - pm1)) *
        ((G' pm1 * ENNReal.ofReal pm1) *
          (G' (pm1 * (1 - G pm1)) * ENNReal.ofReal pm1 * ENNReal.ofReal |x - y|)) :=
      s3.trans (mul_le_mul_of_nonneg_left c12 zero_le)
    have c1234 := s4.trans (mul_le_mul_of_nonneg_left c123
      (zero_le : 0 ≤ G' (1 - (1 - pm1) * G pm1) * ENNReal.ofReal (1 - pm1)))
    simp only [Function.comp_apply, Function.iterate_succ, Function.iterate_zero, id_eq]
    exact c1234.trans_eq (by ring)
  have hiff := thm_kappa3_special_part2_iff χ hpm1 hp1 hsum
  obtain ⟨⟨hLS, hLfix, _, _⟩, _, _, _⟩ := thm_1 χ hpm1 le_rfl hp1 (by linarith) 3
  let L := matL χ pm1 0 p1 3
  have hL_ent := matH_p0_zero_entries χ hsum L
  have hL00 : L 0 0 = kappa3b χ p1 (kappa3b χ p1 (L 1 1)) := by
    simpa [L] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hLfix).symm.trans hL_ent.1
  have hL11 : L 1 1 = kappa3a χ pm1 (kappa3a χ pm1 (L 0 0)) := by
    simpa [L] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hLfix).symm.trans
      hL_ent.2.2.2
  have hL00_fix : ((kappa3b χ p1)^[2] ∘ (kappa3a χ pm1)^[2]) (L 0 0) = L 0 0 := by
    simp only [Function.comp_apply, Function.iterate_succ, Function.iterate_zero, id_eq]
    rw [← hL11, ← hL00]
  have huniq_F : ∃! x ∈ Icc (0 : ℝ) 1, ((kappa3b χ p1)^[2] ∘ (kappa3a χ pm1)^[2]) x = x := by
    refine ⟨L 0 0, ⟨hLS 0 0, hL00_fix⟩, fun x ⟨hx_mem, hx_fix⟩ ↦ ?_⟩
    have hx_lb : G pm1 ≤ x := by
      rw [← hx_fix]
      exact hb_lb _ (hb_m (ha_m (ha_m hx_mem)))
    have hL_lb : G pm1 ≤ L 0 0 := by
      rw [← hL00_fix]
      exact hb_lb _ (hb_m (ha_m (ha_m (hLS 0 0))))
    by_contra hne
    have hpos : 0 < ENNReal.ofReal |x - L 0 0| :=
      ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hne))
    have hbd := hlip x ⟨hx_lb, hx_mem.2⟩ (L 0 0) ⟨hL_lb, (hLS 0 0).2⟩
    rw [hx_fix, hL00_fix] at hbd
    have hlt : ((ENNReal.ofReal pm1) ^ 2 * (ENNReal.ofReal (1 - pm1)) ^ 2 * G' 1 * G' pm1 *
        G' (1 - (1 - pm1) * G pm1) * G' (pm1 * (1 - G pm1))) *
          ENNReal.ofReal |x - L 0 0| < ENNReal.ofReal |x - L 0 0| := by
      simpa using ENNReal.mul_lt_mul_left hpos.ne' ENNReal.ofReal_ne_top hcond
    exact (hbd.trans_lt hlt).false
  have huniq_M :
      ∃! y ∈ Icc (0 : ℝ) 1, (kappa3b χ p1 ∘ (kappa3a χ pm1)^[2] ∘ kappa3b χ p1) y = y := by
    obtain ⟨x₀, ⟨hx₀_mem, hx₀_fix⟩, hx₀_uniq⟩ := huniq_F
    let y₀ := kappa3b χ p1 ((kappa3a χ pm1)^[2] x₀)
    have hy₀_mem : y₀ ∈ Icc (0 : ℝ) 1 := hb_m (ha_m (ha_m hx₀_mem))
    have hby₀ : kappa3b χ p1 y₀ = x₀ := hx₀_fix
    have hy₀_fix : (kappa3b χ p1 ∘ (kappa3a χ pm1)^[2] ∘ kappa3b χ p1) y₀ = y₀ := by
      simp only [Function.comp_apply]; rw [hby₀]
    refine ⟨y₀, ⟨hy₀_mem, hy₀_fix⟩, fun y ⟨hy_mem, hy_fix⟩ ↦ ?_⟩
    have hby_mem : kappa3b χ p1 y ∈ Icc (0 : ℝ) 1 := hb_m hy_mem
    have hby_fix : ((kappa3b χ p1)^[2] ∘ (kappa3a χ pm1)^[2]) (kappa3b χ p1 y) =
        kappa3b χ p1 y := by
      simp only [Function.comp_apply, Function.iterate_succ, Function.iterate_zero, id_eq]
        at hy_fix ⊢
      rw [hy_fix]
    have hby_eq : kappa3b χ p1 y = x₀ := hx₀_uniq (kappa3b χ p1 y) ⟨hby_mem, hby_fix⟩
    calc y = kappa3b χ p1 ((kappa3a χ pm1)^[2] (kappa3b χ p1 y)) := hy_fix.symm
      _ = y₀ := by rw [hby_eq]
  have hd11 := hiff.2.1.mpr huniq_F
  have hd22 := hiff.1.mp hd11
  have hd12 := hiff.2.2.2.mpr huniq_M
  have hd21 := hiff.2.2.1.mp hd12
  refine ⟨huniq_F, huniq_M, fun i j hi1 hi3 hj1 hj3 ↦ ?_⟩
  have hi_cases : i = 1 ∨ i = 2 := by omega
  have hj_cases : j = 1 ∨ j = 2 := by omega
  rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl
  · exact hd11
  · exact hd12
  · exact hd21
  · exact hd22

/-- Combined statement of **Theorem 4.6** of `arXiv:2406.00831v2`
(incorporating the repaired derivative bound in part `(2)`). -/
theorem thm_kappa3_special :
    (∀ α : ℝ, 0 ≤ α → (α < 242915 / 1000000 ∨ 257162 / 100000 < α) →
      ∀ i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 →
        drawProb (Measure.dirac 2) (1 / (α ^ 2 + α + 1)) (α / (α ^ 2 + α + 1))
          (α ^ 2 / (α ^ 2 + α + 1)) 3 i j = 0) ∧
    (∀ (χ : Measure ℕ) [IsProbabilityMeasure χ] (pm1 p1 : ℝ),
      0 ≤ pm1 → 0 ≤ p1 → pm1 + p1 = 1 →
      ((drawProb χ pm1 0 p1 3 1 1 = 0 ↔ drawProb χ pm1 0 p1 3 2 2 = 0) ∧
       (drawProb χ pm1 0 p1 3 1 1 = 0 ↔
         ∃! x ∈ Icc (0 : ℝ) 1, ((kappa3b χ p1)^[2] ∘ (kappa3a χ pm1)^[2]) x = x) ∧
       (drawProb χ pm1 0 p1 3 1 2 = 0 ↔ drawProb χ pm1 0 p1 3 2 1 = 0) ∧
       (drawProb χ pm1 0 p1 3 1 2 = 0 ↔
         ∃! x ∈ Icc (0 : ℝ) 1,
           (kappa3b χ p1 ∘ (kappa3a χ pm1)^[2] ∘ kappa3b χ p1) x = x)) ∧
      ((let G := TauCeti.Probability.pgf id χ
        let G' := pgfDerivENNReal χ
        (ENNReal.ofReal pm1) ^ 2 * (ENNReal.ofReal (1 - pm1)) ^ 2 * G' 1 * G' pm1 *
          G' (1 - (1 - pm1) * G pm1) * G' (pm1 * (1 - G pm1)) < 1) →
        ∀ i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 → drawProb χ pm1 0 p1 3 i j = 0)) :=
  ⟨fun _ hα hdom ↦ thm_kappa3_special_part1 hα hdom,
   fun χ _ _ _ hpm1 hp1 hsum ↦
     ⟨thm_kappa3_special_part2_iff χ hpm1 hp1 hsum,
      fun hcond ↦ (thm_kappa3_special_part2_repaired χ hpm1 hp1 hsum hcond).2.2⟩⟩

private lemma four_deriv_prod_lt_one {pm1 g1 gp ga gb : ℝ}
    (hpm1_0 : 0 ≤ pm1) (hpm1_1 : pm1 ≤ 1)
    (hgp_0 : 0 ≤ gp) (_hga_0 : 0 ≤ ga) (hgb_0 : 0 ≤ gb)
    (hg1 : g1 = 2) (hga : ga ≤ 2) (hgb : gb ≤ 2)
    (hgp_lt : pm1 < 1 → gp < 2) :
    pm1 ^ 2 * (1 - pm1) ^ 2 * g1 * gp * ga * gb < 1 := by
  rcases eq_or_lt_of_le hpm1_0 with rfl | hpos
  · simp
  · rcases eq_or_lt_of_le hpm1_1 with rfl | hlt1
    · simp
    · have hprod_pm1 : pm1 ^ 2 * (1 - pm1) ^ 2 ≤ 1 / 16 := by
        have h14 : pm1 * (1 - pm1) ≤ 1 / 4 := by nlinarith [sq_nonneg (pm1 - 1 / 2)]
        have hsq := pow_le_pow_left₀ (mul_nonneg hpos.le (by linarith)) h14 2
        linarith [show (pm1 * (1 - pm1)) ^ 2 = pm1 ^ 2 * (1 - pm1) ^ 2 by ring,
          show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num, hsq]
      have hgp2 : gp < 2 := hgp_lt hlt1
      have hprod_g : g1 * gp * ga * gb < 16 := by
        rw [hg1]
        have h1 : 2 * gp < 4 := by linarith
        have h2 : 2 * gp * ga ≤ 2 * gp * 2 :=
          mul_le_mul_of_nonneg_left hga (by positivity)
        have h3 : 2 * gp * ga * gb ≤ (2 * gp * 2) * 2 :=
          mul_le_mul h2 hgb hgb_0 (by positivity)
        linarith
      have hpos_pm1 : 0 < pm1 ^ 2 * (1 - pm1) ^ 2 := by positivity
      calc pm1 ^ 2 * (1 - pm1) ^ 2 * g1 * gp * ga * gb
          = (pm1 ^ 2 * (1 - pm1) ^ 2) * (g1 * gp * ga * gb) := by ring
        _ < (pm1 ^ 2 * (1 - pm1) ^ 2) * 16 := mul_lt_mul_of_pos_left hprod_g hpos_pm1
        _ ≤ (1 / 16) * 16 := mul_le_mul_of_nonneg_right hprod_pm1 (by norm_num)
        _ = 1 := by norm_num

/-- **Corollary 1** of `arXiv:2406.00831v2`: when $\kappa = 3$, $p_0 = 0$
($p_{-1} + p_1 = 1$), and $\chi$ is either the Dirac measure at $2$ (`Measure.dirac 2`) or
$\mathrm{Poisson}(2)$ (`ProbabilityTheory.poissonMeasure 2`), `drawProb χ pm1 0 p1 3 i j = 0` for
all $(i, j) \in \{1, 2\}^2$. -/
theorem cor_1 {χ : Measure ℕ} {pm1 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp1 : 0 ≤ p1) (hsum : pm1 + p1 = 1)
    (hχ : χ = Measure.dirac 2 ∨ χ = ProbabilityTheory.poissonMeasure 2) :
    ∀ i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 → drawProb χ pm1 0 p1 3 i j = 0 := by
  have hpm1_1 : pm1 ≤ 1 := by linarith
  rcases hχ with rfl | rfl
  · have hGp : TauCeti.Probability.pgf id (Measure.dirac 2) = fun x : ℝ ↦ x ^ 2 := by
      funext x; simp [TauCeti.Probability.pgf_def]
    have hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id (Measure.dirac 2))
        (Icc (0 : ℝ) 1) := by
      rw [hGp]; exact (differentiable_pow 2).differentiableOn
    have hd : ∀ t ∈ Icc (0 : ℝ) 1,
        derivWithin (TauCeti.Probability.pgf id (Measure.dirac 2)) (Icc (0 : ℝ) 1) t = 2 * t := by
      intro t ht; rw [hGp]
      simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)
    have hg_mem : TauCeti.Probability.pgf id (Measure.dirac 2) pm1 ∈ Icc (0 : ℝ) 1 :=
      mapsTo_pgf_Icc _ ⟨hpm1, hpm1_1⟩
    have ha_mem : 1 - (1 - pm1) * TauCeti.Probability.pgf id (Measure.dirac 2) pm1 ∈
        Icc (0 : ℝ) 1 := ⟨by nlinarith [hg_mem.2], by nlinarith [hg_mem.1]⟩
    have hb_mem : pm1 * (1 - TauCeti.Probability.pgf id (Measure.dirac 2) pm1) ∈
        Icc (0 : ℝ) 1 := ⟨by nlinarith [hg_mem.2], by nlinarith [hg_mem.1]⟩
    have hreal :
        let G := TauCeti.Probability.pgf id (Measure.dirac 2)
        let G' := derivWithin G (Icc (0 : ℝ) 1)
        pm1 ^ 2 * (1 - pm1) ^ 2 * G' 1 * G' pm1 *
          G' (1 - (1 - pm1) * G pm1) * G' (pm1 * (1 - G pm1)) < 1 := by
      dsimp only
      rw [hd 1 ⟨zero_le_one, le_rfl⟩, hd pm1 ⟨hpm1, hpm1_1⟩, hd _ ha_mem, hd _ hb_mem]
      exact four_deriv_prod_lt_one hpm1 hpm1_1 (by linarith) (by linarith [ha_mem.1])
        (by linarith [hb_mem.1]) (by norm_num) (by linarith [ha_mem.2]) (by linarith [hb_mem.2])
        (fun hlt ↦ by linarith)
    refine (thm_kappa3_special_part2_repaired (Measure.dirac 2) hpm1 hp1 hsum ?_).2.2
    dsimp only
    have hn1 := derivWithin_pgf_Icc_nonneg (Measure.dirac 2) hG ⟨zero_le_one, le_rfl⟩
    have hnp := derivWithin_pgf_Icc_nonneg (Measure.dirac 2) hG ⟨hpm1, hpm1_1⟩
    have hna := derivWithin_pgf_Icc_nonneg (Measure.dirac 2) hG ha_mem
    rw [pgfDerivENNReal_eq_ofReal_derivWithin _ hG ⟨zero_le_one, le_rfl⟩,
      pgfDerivENNReal_eq_ofReal_derivWithin _ hG ⟨hpm1, hpm1_1⟩,
      pgfDerivENNReal_eq_ofReal_derivWithin _ hG ha_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin _ hG hb_mem,
      ← ENNReal.ofReal_pow hpm1 2, ← ENNReal.ofReal_pow (by linarith) 2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_lt_one.mpr hreal
  · let μ := ProbabilityTheory.poissonMeasure (2 : ℝ≥0)
    have hGp : TauCeti.Probability.pgf id μ = fun x : ℝ ↦ Real.exp (2 * (x - 1)) :=
      funext (TauCeti.Probability.pgf_poissonMeasure (2 : ℝ≥0))
    have hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id μ) (Icc (0 : ℝ) 1) := by
      rw [hGp]
      exact (((differentiable_id.sub_const 1).const_mul 2).exp).differentiableOn
    have hd : ∀ t ∈ Icc (0 : ℝ) 1,
        derivWithin (TauCeti.Probability.pgf id μ) (Icc (0 : ℝ) 1) t =
          2 * Real.exp (2 * (t - 1)) := by
      intro t ht; rw [hGp]
      have hdt : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * (x - 1)))
          (2 * Real.exp (2 * (t - 1))) t := by
        simpa [mul_comm] using (((hasDerivAt_id t).sub_const 1).const_mul (2 : ℝ)).exp
      exact hdt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    have hg_mem : TauCeti.Probability.pgf id μ pm1 ∈ Icc (0 : ℝ) 1 :=
      mapsTo_pgf_Icc _ ⟨hpm1, hpm1_1⟩
    have ha_mem : 1 - (1 - pm1) * TauCeti.Probability.pgf id μ pm1 ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hg_mem.2], by nlinarith [hg_mem.1]⟩
    have hb_mem : pm1 * (1 - TauCeti.Probability.pgf id μ pm1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hg_mem.2], by nlinarith [hg_mem.1]⟩
    have hreal :
        let G := TauCeti.Probability.pgf id μ
        let G' := derivWithin G (Icc (0 : ℝ) 1)
        pm1 ^ 2 * (1 - pm1) ^ 2 * G' 1 * G' pm1 *
          G' (1 - (1 - pm1) * G pm1) * G' (pm1 * (1 - G pm1)) < 1 := by
      dsimp only
      rw [hd 1 ⟨zero_le_one, le_rfl⟩, hd pm1 ⟨hpm1, hpm1_1⟩, hd _ ha_mem, hd _ hb_mem]
      refine four_deriv_prod_lt_one hpm1 hpm1_1 (by positivity) (by positivity) (by positivity)
        (by simp) ?_ ?_ (fun hlt ↦ ?_)
      · have hexp : Real.exp (2 * (1 - (1 - pm1) * TauCeti.Probability.pgf id μ pm1 - 1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [ha_mem.2])
        linarith
      · have hexp : Real.exp (2 * (pm1 * (1 - TauCeti.Probability.pgf id μ pm1) - 1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [hb_mem.2])
        linarith
      · have hexp : Real.exp (2 * (pm1 - 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
    refine (thm_kappa3_special_part2_repaired μ hpm1 hp1 hsum ?_).2.2
    dsimp only
    have hn1 := derivWithin_pgf_Icc_nonneg μ hG ⟨zero_le_one, le_rfl⟩
    have hnp := derivWithin_pgf_Icc_nonneg μ hG ⟨hpm1, hpm1_1⟩
    have hna := derivWithin_pgf_Icc_nonneg μ hG ha_mem
    rw [pgfDerivENNReal_eq_ofReal_derivWithin _ hG ⟨zero_le_one, le_rfl⟩,
      pgfDerivENNReal_eq_ofReal_derivWithin _ hG ⟨hpm1, hpm1_1⟩,
      pgfDerivENNReal_eq_ofReal_derivWithin _ hG ha_mem,
      pgfDerivENNReal_eq_ofReal_derivWithin _ hG hb_mem,
      ← ENNReal.ofReal_pow hpm1 2, ← ENNReal.ofReal_pow (by linarith) 2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_lt_one.mpr hreal

end RepairedAndCorollary

end Papers.arxiv_2406_00831
