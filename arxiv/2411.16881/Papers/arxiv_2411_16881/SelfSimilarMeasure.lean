module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Axinn, Calvin Osborne, Kasso A.
   Okoudjou, Olivia Rigatti, Helen Shi, "Orthogonal Polynomials on Bubble-Diamond Fractals",
   arXiv:2411.16881v1, https://arxiv.org/abs/2411.16881. Copyright (c) 2025 Elena Axinn, Calvin
   Osborne, Kasso A. Okoudjou, Olivia Rigatti, Helen Shi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2411_16881.Fractal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symbolic Coding, Compactness, and Self-Similar Measure on $K_b$

Symbolic address map $\pi_b : (\mathbb{N} \to \mathrm{Fin}(b + 2)) \to K_b$, compactness of
$K_b$ and the iterated function system identity $K_b = \bigcup_{i=1}^{b+2} \overline{F}_i(K_b)$,
the self-similar Borel probability measure $\mu$ on $K_b$ (`eq:selfsimilarmeasure`), and
continuous extensions of finite-energy functions to $K_b$.

## Main declarations
- `Papers.arxiv_2411_16881.wordMapStar`: Iterated cell map $F_w$ on $V_*$.
- `Papers.arxiv_2411_16881.wordMap`: Iterated cell map $\overline{F}_w$ on $K_b$.
- `Papers.arxiv_2411_16881.codingMap`: Symbolic coding surjection $\pi_b : \Omega_b \to K_b$.
- `Papers.arxiv_2411_16881.compactSpace_bubbleDiamondFractal`: Compactness of $K_b$.
- `Papers.arxiv_2411_16881.selfSimilarMeasure`: Self-similar Borel probability measure $\mu$.
- `Papers.arxiv_2411_16881.extendFractal`: Continuous extension of
  $f \in \mathrm{dom}\,\mathcal{E}$ to $K_b$.
- `Papers.arxiv_2411_16881.tentFunction`: Level-$m$ piecewise harmonic tent function
  $\psi_x^{(m)}$ on $K_b$.

## Source correspondence
- Iterated function system identity (Section 2.2): `codingMap_surjective`, `fractal_ifs_eq_univ`.
- Self-similar measure $\mu$ (Section 2.2): `selfSimilarMeasure`,
  `selfSimilarMeasure_integral`, `selfSimilarMeasure_word_integral`.

## Formalization Notes
- None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_16881

open MeasureTheory Filter Topology

instance instNonemptyBubbleDiamondFractal (b : ℕ) : Nonempty (BubbleDiamondFractal b) :=
  ⟨q1Fractal b⟩

instance instMeasurableSpaceBubbleDiamondFractal (b : ℕ) :
    MeasurableSpace (BubbleDiamondFractal b) :=
  borel (BubbleDiamondFractal b)

instance instBorelSpaceBubbleDiamondFractal (b : ℕ) :
    BorelSpace (BubbleDiamondFractal b) :=
  ⟨rfl⟩

/-- Iterated cell map $F_{w_0} \circ \dots \circ F_{w_{m-1}} : V_* \to V_*$ for a finite word
$w \in \mathrm{List}(\mathrm{Fin}(b + 2))$. -/
def wordMapStar (b : ℕ) : List (Fin (b + 2)) → BDVertexStar b → BDVertexStar b
  | [], p => p
  | i :: w, p => cellMapStar b i (wordMapStar b w p)

/-- Iterated cell map $\overline{F}_{w_0} \circ \dots \circ \overline{F}_{w_{m-1}} : K_b \to K_b$
for a finite word $w \in \mathrm{List}(\mathrm{Fin}(b + 2))$. -/
def wordMap (b : ℕ) : List (Fin (b + 2)) → BubbleDiamondFractal b → BubbleDiamondFractal b
  | [], x => x
  | i :: w, x => fractalCellMap b i (wordMap b w x)

@[simp]
theorem wordMapStar_nil (b : ℕ) (p : BDVertexStar b) : wordMapStar b [] p = p := rfl

@[simp]
theorem wordMapStar_cons (b : ℕ) (i : Fin (b + 2)) (w : List (Fin (b + 2))) (p : BDVertexStar b) :
    wordMapStar b (i :: w) p = cellMapStar b i (wordMapStar b w p) := rfl

@[simp]
theorem wordMap_nil (b : ℕ) (x : BubbleDiamondFractal b) : wordMap b [] x = x := rfl

@[simp]
theorem wordMap_cons (b : ℕ) (i : Fin (b + 2)) (w : List (Fin (b + 2)))
    (x : BubbleDiamondFractal b) :
    wordMap b (i :: w) x = fractalCellMap b i (wordMap b w x) := rfl

theorem wordMap_coe {b : ℕ} (hb : 1 ≤ b) (w : List (Fin (b + 2))) (p : BDVertexStar b) :
    wordMap b w (p : BubbleDiamondFractal b) = (wordMapStar b w p : BubbleDiamondFractal b) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
      simp only [wordMap_cons, wordMapStar_cons, ih, fractalCellMap_coe hb]

theorem wordMap_lipschitz {b : ℕ} (hb : 1 ≤ b) (w : List (Fin (b + 2))) :
    LipschitzWith ⟨(renormConst b) ^ w.length, pow_nonneg (renormConst_pos hb).le _⟩
      (wordMap b w) := by
  induction w with
  | nil =>
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [wordMap_nil, List.length_nil, pow_zero]
      exact le_mul_of_one_le_left dist_nonneg le_rfl
  | cons i w ih =>
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [wordMap_cons, List.length_cons, pow_succ']
      calc
        dist (fractalCellMap b i (wordMap b w x)) (fractalCellMap b i (wordMap b w y)) ≤
            renormConst b * dist (wordMap b w x) (wordMap b w y) :=
          (fractalCellMap_lipschitz hb i).dist_le_mul _ _
        _ ≤ renormConst b * ((renormConst b) ^ w.length * dist x y) :=
          mul_le_mul_of_nonneg_left (ih.dist_le_mul x y) (renormConst_pos hb).le
        _ = (renormConst b * (renormConst b) ^ w.length) * dist x y := by ring

theorem wordMap_append (b : ℕ) (w₁ w₂ : List (Fin (b + 2))) (x : BubbleDiamondFractal b) :
    wordMap b (w₁ ++ w₂) x = wordMap b w₁ (wordMap b w₂ x) := by
  induction w₁ with
  | nil => rfl
  | cons i w₁ ih => simp [ih]

/-- Step diameter constant $C_b = \max_{i} \mathrm{dist}(\overline{F}_i(q_1), q_1)$ on
$K_b$. -/
def cellStepDiam (b : ℕ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    (fun i : Fin (b + 2) ↦ dist (fractalCellMap b i (q1Fractal b)) (q1Fractal b))

theorem cellStepDiam_nonneg (b : ℕ) : 0 ≤ cellStepDiam b := by
  unfold cellStepDiam
  exact dist_nonneg.trans (Finset.le_sup' (fun i ↦ dist (fractalCellMap b i (q1Fractal b))
    (q1Fractal b)) (Finset.mem_univ 0))

theorem dist_fractalCellMap_q1_le (b : ℕ) (i : Fin (b + 2)) :
    dist (fractalCellMap b i (q1Fractal b)) (q1Fractal b) ≤ cellStepDiam b :=
  Finset.le_sup' (fun j ↦ dist (fractalCellMap b j (q1Fractal b)) (q1Fractal b))
    (Finset.mem_univ i)

/-- Level-$m$ symbolic approximation $\overline{F}_{\omega_0} \circ \dots \circ
\overline{F}_{\omega_{m-1}}(q_1)$ for an infinite address $\omega : \mathbb{N} \to
\mathrm{Fin}(b + 2)$. -/
def codingApprox (b : ℕ) (ω : ℕ → Fin (b + 2)) (m : ℕ) : BubbleDiamondFractal b :=
  wordMap b (List.ofFn (fun k : Fin m ↦ ω k)) (q1Fractal b)

theorem codingApprox_def (b : ℕ) (ω : ℕ → Fin (b + 2)) (m : ℕ) :
    codingApprox b ω m = wordMap b (List.ofFn (fun k : Fin m ↦ ω k)) (q1Fractal b) := rfl

theorem codingApprox_zero (b : ℕ) (ω : ℕ → Fin (b + 2)) :
    codingApprox b ω 0 = q1Fractal b := rfl

theorem codingApprox_succ (b : ℕ) (ω : ℕ → Fin (b + 2)) (m : ℕ) :
    codingApprox b ω (m + 1) =
      wordMap b (List.ofFn (fun k : Fin m ↦ ω k)) (fractalCellMap b (ω m) (q1Fractal b)) := by
  unfold codingApprox
  have hof : List.ofFn (fun k : Fin (m + 1) ↦ ω k) =
      List.ofFn (fun k : Fin m ↦ ω k) ++ [ω m] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  rw [hof, wordMap_append]
  rfl

theorem dist_codingApprox_succ_le {b : ℕ} (hb : 1 ≤ b) (ω : ℕ → Fin (b + 2)) (m : ℕ) :
    dist (codingApprox b ω m) (codingApprox b ω (m + 1)) ≤
      cellStepDiam b * (renormConst b) ^ m := by
  rw [codingApprox, codingApprox_succ]
  have hlip := (wordMap_lipschitz hb (List.ofFn (fun k : Fin m ↦ ω k))).dist_le_mul
    (q1Fractal b) (fractalCellMap b (ω m) (q1Fractal b))
  have hlen : (List.ofFn (fun k : Fin m ↦ ω k)).length = m := List.length_ofFn
  rw [hlen] at hlip
  calc
    dist (wordMap b (List.ofFn (fun k : Fin m ↦ ω k)) (q1Fractal b))
        (wordMap b (List.ofFn (fun k : Fin m ↦ ω k)) (fractalCellMap b (ω m) (q1Fractal b))) ≤
      (renormConst b) ^ m * dist (q1Fractal b) (fractalCellMap b (ω m) (q1Fractal b)) := hlip
    _ = dist (fractalCellMap b (ω m) (q1Fractal b)) (q1Fractal b) * (renormConst b) ^ m := by
      rw [dist_comm, mul_comm]
    _ ≤ cellStepDiam b * (renormConst b) ^ m :=
      mul_le_mul_of_nonneg_right (dist_fractalCellMap_q1_le b (ω m))
        (pow_nonneg (renormConst_pos hb).le _)

theorem cauchySeq_codingApprox {b : ℕ} (hb : 1 ≤ b) (ω : ℕ → Fin (b + 2)) :
    CauchySeq (codingApprox b ω) :=
  cauchySeq_of_le_geometric (renormConst b) (cellStepDiam b)
    ((renormConst_lt_half b).trans (by norm_num)) (dist_codingApprox_succ_le hb ω)

/-- Symbolic coding map $\pi_b : (\mathbb{N} \to \mathrm{Fin}(b + 2)) \to K_b$. -/
def codingMap (b : ℕ) (ω : ℕ → Fin (b + 2)) : BubbleDiamondFractal b :=
  limUnder atTop (codingApprox b ω)

theorem tendsto_codingApprox {b : ℕ} (hb : 1 ≤ b) (ω : ℕ → Fin (b + 2)) :
    Tendsto (codingApprox b ω) atTop (𝓝 (codingMap b ω)) :=
  (cauchySeq_codingApprox hb ω).tendsto_limUnder

theorem dist_codingApprox_codingMap_le {b : ℕ} (hb : 1 ≤ b) (ω : ℕ → Fin (b + 2)) (n : ℕ) :
    dist (codingApprox b ω n) (codingMap b ω) ≤
      cellStepDiam b * (renormConst b) ^ n / (1 - renormConst b) :=
  dist_le_of_le_geometric_of_tendsto (renormConst b) (cellStepDiam b)
    ((renormConst_lt_half b).trans (by norm_num))
    (dist_codingApprox_succ_le hb ω) (tendsto_codingApprox hb ω) n

/-- Prepend a symbol to an infinite address $\omega : \mathbb{N} \to \alpha$. -/
def addrCons {α : Type*} (i : α) (ω : ℕ → α) : ℕ → α
  | 0 => i
  | n + 1 => ω n

theorem addrCons_zero {α : Type*} (i : α) (ω : ℕ → α) : addrCons i ω 0 = i := rfl

theorem addrCons_succ {α : Type*} (i : α) (ω : ℕ → α) (n : ℕ) :
    addrCons i ω (n + 1) = ω n := rfl

theorem codingApprox_addrCons (b : ℕ) (i : Fin (b + 2)) (ω : ℕ → Fin (b + 2)) (m : ℕ) :
    codingApprox b (addrCons i ω) (m + 1) = fractalCellMap b i (codingApprox b ω m) := by
  unfold codingApprox
  rw [List.ofFn_succ]
  rfl

/-- Self-similarity equivariance $\pi_b(i \cdot \omega) = \overline{F}_i(\pi_b(\omega))$. -/
theorem codingMap_addrCons {b : ℕ} (hb : 1 ≤ b) (i : Fin (b + 2)) (ω : ℕ → Fin (b + 2)) :
    codingMap b (addrCons i ω) = fractalCellMap b i (codingMap b ω) := by
  have h1 : Tendsto (fun m ↦ codingApprox b (addrCons i ω) (m + 1)) atTop
      (𝓝 (codingMap b (addrCons i ω))) :=
    (tendsto_codingApprox hb (addrCons i ω)).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m ↦ fractalCellMap b i (codingApprox b ω m)) atTop
      (𝓝 (fractalCellMap b i (codingMap b ω))) :=
    ((fractalCellMap_lipschitz hb i).continuous.tendsto _).comp (tendsto_codingApprox hb ω)
  simp_rw [codingApprox_addrCons] at h1
  exact tendsto_nhds_unique h1 h2

/-- Continuity of the symbolic coding map $\pi_b : (\mathbb{N} \to \mathrm{Fin}(b + 2))
\to K_b$. -/
theorem continuous_codingMap {b : ℕ} (hb : 1 ≤ b) : Continuous (codingMap b) := by
  refine continuous_iff_continuousAt.mpr fun ω ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hr_nonneg : 0 ≤ renormConst b := (renormConst_pos hb).le
  have hr_lt : renormConst b < 1 := (renormConst_lt_half b).trans (by norm_num)
  have h1r : 0 < 1 - renormConst b := sub_pos.mpr hr_lt
  let C := 2 * cellStepDiam b / (1 - renormConst b) + 1
  have hC : 0 < C := by
    have : 0 ≤ 2 * cellStepDiam b / (1 - renormConst b) :=
      div_nonneg (mul_nonneg zero_le_two (cellStepDiam_nonneg b)) h1r.le
    linarith
  have htend : Tendsto (fun n : ℕ ↦ C * (renormConst b) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hN' : C * (renormConst b) ^ N < ε := by
    have h0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC.le (pow_nonneg hr_nonneg N))] at h0
    exact h0
  let U : Set (ℕ → Fin (b + 2)) := { ω' | ∀ k < N, ω' k = ω k }
  have hU_open : IsOpen U := by
    have hfin : U = ⋂ k ∈ Finset.range N, { ω' | ω' k = ω k } := by
      ext ω'
      simp [U]
    rw [hfin]
    refine isOpen_biInter_finset fun k _ ↦ ?_
    exact ((@continuous_pi_iff (ℕ → Fin (b + 2)) ℕ (fun _ ↦ Fin (b + 2)) _ _ id).mp
      continuous_id k).isOpen_preimage ({ω k} : Set (Fin (b + 2))) (isOpen_discrete _)
  refine eventually_nhds_iff.mpr ⟨U, fun ω' hω' ↦ ?_, hU_open, fun _ _ ↦ rfl⟩
  have happrox : codingApprox b ω' N = codingApprox b ω N := by
    unfold codingApprox
    congr 1
    rw [List.ofFn_inj]
    ext ⟨k, hk⟩
    exact congrArg Fin.val (hω' k hk)
  have hd1 := dist_codingApprox_codingMap_le hb ω' N
  have hd2 := dist_codingApprox_codingMap_le hb ω N
  rw [happrox] at hd1
  calc
    dist (codingMap b ω') (codingMap b ω) ≤
        dist (codingMap b ω') (codingApprox b ω N) +
          dist (codingApprox b ω N) (codingMap b ω) := dist_triangle _ _ _
    _ ≤ cellStepDiam b * (renormConst b) ^ N / (1 - renormConst b) +
          cellStepDiam b * (renormConst b) ^ N / (1 - renormConst b) :=
        add_le_add (by simpa [dist_comm] using hd1) hd2
    _ = (2 * cellStepDiam b / (1 - renormConst b)) * (renormConst b) ^ N := by ring
    _ ≤ C * (renormConst b) ^ N :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (pow_nonneg hr_nonneg N)
    _ < ε := hN'

theorem codingMap_const_left {b : ℕ} (hb : 1 ≤ b) :
    codingMap b (fun _ ↦ ⟨b, by omega⟩) = q1Fractal b := by
  have hfix : fractalCellMap b ⟨b, by omega⟩ (q1Fractal b) = q1Fractal b := by
    change fractalCellMap b ⟨b, by omega⟩ (q1Star b : BubbleDiamondFractal b) =
      (q1Star b : BubbleDiamondFractal b)
    rw [fractalCellMap_coe hb]
    congr 1
    change cellMapStar b ⟨b, by omega⟩ (toVertexStar b 0 (q1Vertex b 0)) =
      toVertexStar b 0 (q1Vertex b 0)
    rw [cellMapStar_toVertexStar, cellMap_left_q1, toVertexStar_q1Vertex]
    rfl
  have happrox : ∀ m : ℕ, codingApprox b (fun _ ↦ ⟨b, by omega⟩) m = q1Fractal b := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        have hcons : addrCons (⟨b, by omega⟩ : Fin (b + 2)) (fun _ ↦ ⟨b, by omega⟩) =
            (fun _ ↦ ⟨b, by omega⟩) := by
          ext n; cases n <;> rfl
        have hstep : codingApprox b (fun _ ↦ ⟨b, by omega⟩) (m + 1) =
            fractalCellMap b ⟨b, by omega⟩ (codingApprox b (fun _ ↦ ⟨b, by omega⟩) m) := by
          nth_rw 1 [← hcons]
          exact codingApprox_addrCons b ⟨b, by omega⟩ (fun _ ↦ ⟨b, by omega⟩) m
        rw [hstep, ih, hfix]
  have hlim : codingApprox b (fun _ ↦ ⟨b, by omega⟩) = fun _ ↦ q1Fractal b := funext happrox
  refine tendsto_nhds_unique (tendsto_codingApprox hb _) ?_
  rw [hlim]
  exact tendsto_const_nhds

theorem codingMap_const_right {b : ℕ} (hb : 1 ≤ b) :
    codingMap b (fun _ ↦ ⟨b + 1, by omega⟩) = q2Fractal b := by
  have hstep : fractalCellMap b ⟨b + 1, by omega⟩ (q2Fractal b) = q2Fractal b := by
    change fractalCellMap b ⟨b + 1, by omega⟩ (q2Star b : BubbleDiamondFractal b) =
      (q2Star b : BubbleDiamondFractal b)
    rw [fractalCellMap_coe hb]
    congr 1
    change cellMapStar b ⟨b + 1, by omega⟩ (toVertexStar b 0 (q2Vertex b 0)) =
      toVertexStar b 0 (q2Vertex b 0)
    rw [cellMapStar_toVertexStar, cellMap_right_q2, toVertexStar_q2Vertex]
    rfl
  have hdist : ∀ m : ℕ, dist (codingApprox b (fun _ ↦ ⟨b + 1, by omega⟩) m) (q2Fractal b) ≤
      dist (q1Fractal b) (q2Fractal b) * (renormConst b) ^ m := by
    intro m
    induction m with
    | zero => simp [codingApprox_zero]
    | succ m ih =>
        have hcons : addrCons (⟨b + 1, by omega⟩ : Fin (b + 2)) (fun _ ↦ ⟨b + 1, by omega⟩) =
            (fun _ ↦ ⟨b + 1, by omega⟩) := by
          ext n; cases n <;> rfl
        have hsucc : codingApprox b (fun _ ↦ ⟨b + 1, by omega⟩) (m + 1) =
            fractalCellMap b ⟨b + 1, by omega⟩
              (codingApprox b (fun _ ↦ ⟨b + 1, by omega⟩) m) := by
          nth_rw 1 [← hcons]
          exact codingApprox_addrCons b ⟨b + 1, by omega⟩ (fun _ ↦ ⟨b + 1, by omega⟩) m
        rw [hsucc]
        calc
          dist (fractalCellMap b ⟨b + 1, by omega⟩
              (codingApprox b (fun _ ↦ ⟨b + 1, by omega⟩) m)) (q2Fractal b) =
            dist (fractalCellMap b ⟨b + 1, by omega⟩
              (codingApprox b (fun _ ↦ ⟨b + 1, by omega⟩) m))
              (fractalCellMap b ⟨b + 1, by omega⟩ (q2Fractal b)) := by rw [hstep]
          _ ≤ renormConst b * dist (codingApprox b (fun _ ↦ ⟨b + 1, by omega⟩) m) (q2Fractal b) :=
            (fractalCellMap_lipschitz hb _).dist_le_mul _ _
          _ ≤ renormConst b * (dist (q1Fractal b) (q2Fractal b) * (renormConst b) ^ m) :=
            mul_le_mul_of_nonneg_left ih (renormConst_pos hb).le
          _ = dist (q1Fractal b) (q2Fractal b) * (renormConst b) ^ (m + 1) := by
            rw [pow_succ']
            ring
  have hlim : Tendsto (codingApprox b (fun _ ↦ ⟨b + 1, by omega⟩)) atTop (𝓝 (q2Fractal b)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ dist_nonneg) hdist ?_
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (renormConst_pos hb).le
        ((renormConst_lt_half b).trans (by norm_num)))
  exact tendsto_nhds_unique (tendsto_codingApprox hb _) hlim

/-- Prepend a finite word $w$ to an infinite address $\omega$. -/
def wordPrepend {α : Type*} : List α → (ℕ → α) → (ℕ → α)
  | [], ω => ω
  | i :: w, ω => addrCons i (wordPrepend w ω)

theorem wordPrepend_nil {α : Type*} (ω : ℕ → α) : wordPrepend [] ω = ω := rfl

theorem wordPrepend_cons {α : Type*} (i : α) (w : List α) (ω : ℕ → α) :
    wordPrepend (i :: w) ω = addrCons i (wordPrepend w ω) := rfl

theorem codingMap_wordPrepend {b : ℕ} (hb : 1 ≤ b) (w : List (Fin (b + 2)))
    (ω : ℕ → Fin (b + 2)) :
    codingMap b (wordPrepend w ω) = wordMap b w (codingMap b ω) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
      simp only [wordPrepend, wordMap_cons, codingMap_addrCons hb, ih]

theorem vertex_in_range_wordMapStar (b : ℕ) :
    (ℓ : ℕ) → ∀ v : BDVertex b ℓ, ∃ w : List (Fin (b + 2)),
      w.length = ℓ ∧
        (toVertexStar b ℓ v = wordMapStar b w (q1Star b) ∨
          toVertexStar b ℓ v = wordMapStar b w (q2Star b))
  | 0, v => by
      refine ⟨[], rfl, ?_⟩
      change Fin 2 at v
      fin_cases v
      · left; rfl
      · right; rfl
  | k + 1, v => by
      refine Quotient.inductionOn v fun ⟨i, u⟩ ↦ ?_
      obtain ⟨w, hlen, hu⟩ := vertex_in_range_wordMapStar b k u
      refine ⟨i :: w, by simp [hlen], ?_⟩
      have hcell : toVertexStar b (k + 1) (Quotient.mk (bdStepSetoid b (bdLevel b k)) (i, u)) =
          cellMapStar b i (toVertexStar b k u) := rfl
      rw [hcell]
      rcases hu with hu1 | hu2
      · left; rw [hu1]; rfl
      · right; rw [hu2]; rfl

/-- Surjectivity of the symbolic coding map $\pi_b : (\mathbb{N} \to \mathrm{Fin}(b + 2))
\to K_b$. -/
theorem codingMap_surjective {b : ℕ} (hb : 1 ≤ b) : Function.Surjective (codingMap b) := by
  have hclosed : IsClosed (Set.range (codingMap b)) :=
    (isCompact_range (continuous_codingMap hb)).isClosed
  have hdense : DenseRange (Coe.coe : BDVertexStar b → BubbleDiamondFractal b) :=
    UniformSpace.Completion.denseRange_coe
  have hsub : Set.range (Coe.coe : BDVertexStar b → BubbleDiamondFractal b) ⊆
      Set.range (codingMap b) := by
    rintro _ ⟨p, rfl⟩
    refine Quotient.inductionOn p fun ⟨ℓ, v⟩ ↦ ?_
    obtain ⟨w, _, hw⟩ := vertex_in_range_wordMapStar b ℓ v
    rcases hw with hw1 | hw2
    · refine ⟨wordPrepend w (fun _ ↦ ⟨b, by omega⟩), ?_⟩
      rw [codingMap_wordPrepend hb, codingMap_const_left hb, q1Fractal_def,
        wordMap_coe hb, ← hw1]
      rfl
    · refine ⟨wordPrepend w (fun _ ↦ ⟨b + 1, by omega⟩), ?_⟩
      rw [codingMap_wordPrepend hb, codingMap_const_right hb, q2Fractal_def,
        wordMap_coe hb, ← hw2]
      rfl
  have huniv : Set.range (codingMap b) = Set.univ := by
    refine Set.univ_subset_iff.mp ?_
    rw [← hdense.closure_range]
    exact hclosed.closure_subset_iff.mpr hsub
  intro x
  have hx : x ∈ Set.range (codingMap b) := huniv ▸ Set.mem_univ x
  exact hx

/-- Compactness of the bubble-diamond fractal $K_b$ for every branching parameter $b \ge 1$. -/
theorem compactSpace_bubbleDiamondFractal {b : ℕ} (hb : 1 ≤ b) :
    CompactSpace (BubbleDiamondFractal b) where
  isCompact_univ := by
    rw [← (codingMap_surjective hb).range_eq]
    exact isCompact_range (continuous_codingMap hb)

/-- Iterated function system self-similarity $K_b = \bigcup_{i=1}^{b+2} \overline{F}_i(K_b)$
(`def:bdf`). -/
theorem fractal_ifs_eq_univ {b : ℕ} (hb : 1 ≤ b) :
    (Set.univ : Set (BubbleDiamondFractal b)) =
      ⋃ i : Fin (b + 2), Set.range (fractalCellMap b i) := by
  ext x
  simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
  obtain ⟨ω, rfl⟩ := codingMap_surjective hb x
  have hcons : addrCons (ω 0) (fun n ↦ ω (n + 1)) = ω := by
    ext n; cases n <;> rfl
  refine ⟨ω 0, codingMap b (fun n ↦ ω (n + 1)), ?_⟩
  rw [← codingMap_addrCons hb, hcons]

/-- Uniform probability mass function on the cell alphabet $\mathrm{Fin}(b + 2)$. -/
def cellUniformPMF (b : ℕ) : PMF (Fin (b + 2)) :=
  PMF.ofFintype (fun _ : Fin (b + 2) ↦ ((↑(b + 2) : ENNReal))⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simp) (by simp))

/-- Product Bernoulli probability measure on symbolic addresses
$\Omega_b = \mathbb{N} \to \mathrm{Fin}(b + 2)$. -/
def symbolicMeasure (b : ℕ) : Measure (ℕ → Fin (b + 2)) :=
  Measure.infinitePi (fun _ ↦ (cellUniformPMF b).toMeasure)

theorem symbolicMeasure_def (b : ℕ) :
    symbolicMeasure b = Measure.infinitePi (fun _ ↦ (cellUniformPMF b).toMeasure) := rfl

instance instIsProbabilityMeasureSymbolicMeasure (b : ℕ) :
    IsProbabilityMeasure (symbolicMeasure b) := by
  unfold symbolicMeasure
  infer_instance

/-- Self-similar Borel probability measure $\mu = (\pi_b)_* \mathbb{P}$ on $K_b$. -/
def selfSimilarMeasure (b : ℕ) : Measure (BubbleDiamondFractal b) :=
  Measure.map (codingMap b) (symbolicMeasure b)

theorem selfSimilarMeasure_def (b : ℕ) :
    selfSimilarMeasure b = Measure.map (codingMap b) (symbolicMeasure b) := rfl

theorem isProbabilityMeasure_selfSimilarMeasure {b : ℕ} (hb : 1 ≤ b) :
    IsProbabilityMeasure (selfSimilarMeasure b) :=
  ⟨by
    rw [selfSimilarMeasure,
      Measure.map_apply (continuous_codingMap hb).measurable MeasurableSet.univ]
    simp⟩

private def shiftEquiv : Unit ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl () => 0
    | Sum.inr n => n + 1
  invFun
    | 0 => Sum.inl ()
    | n + 1 => Sum.inr n
  left_inv x := by rcases x with ⟨⟩ | n <;> rfl
  right_inv n := by cases n <;> rfl

private theorem symbolicMeasure_map_addrCons (b : ℕ) :
    ((cellUniformPMF b).toMeasure.prod (symbolicMeasure b)).map
      (fun p : Fin (b + 2) × (ℕ → Fin (b + 2)) ↦ addrCons p.1 p.2) =
    symbolicMeasure b := by
  let ν := (cellUniformPMF b).toMeasure
  let e := shiftEquiv
  let ψ : (Fin (b + 2) × (ℕ → Fin (b + 2))) ≃ (Unit ⊕ ℕ → Fin (b + 2)) :=
    { toFun := fun p s ↦ match s with | Sum.inl () => p.1 | Sum.inr n => p.2 n
      invFun := fun f ↦ (f (Sum.inl ()), fun n ↦ f (Sum.inr n))
      left_inv := fun ⟨i, ω⟩ ↦ rfl
      right_inv := fun f ↦ by ext s; rcases s with ⟨⟩ | n <;> rfl }
  have hψ_meas : Measurable ψ := by
    refine measurable_pi_iff.mpr fun s ↦ ?_
    rcases s with ⟨⟩ | n
    · exact measurable_fst
    · exact (measurable_pi_apply n).comp measurable_snd
  have hψ_map : (ν.prod (symbolicMeasure b)).map ψ =
      Measure.infinitePi (fun _ : Unit ⊕ ℕ ↦ ν) := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    rw [Measure.map_apply hψ_meas (.pi s.countable_toSet fun _ _ ↦ ht _)]
    have hpre : ψ ⁻¹' ((s : Set (Unit ⊕ ℕ)).pi t) =
        (if Sum.inl () ∈ s then t (Sum.inl ()) else Set.univ) ×ˢ
          ((s.preimage Sum.inr (Sum.inr_injective.injOn) : Set ℕ).pi
            (fun n ↦ t (Sum.inr n))) := by
      ext ⟨i, ω⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_preimage]
      constructor
      · intro h
        refine ⟨?_, fun n hn ↦ h (Sum.inr n) hn⟩
        split_ifs with h0
        · exact h (Sum.inl ()) h0
        · trivial
      · rintro ⟨h0, htail⟩ x hx
        rcases x with ⟨⟩ | n
        · simp only [ite_true, hx] at h0
          exact h0
        · exact htail n hx
    rw [hpre, Measure.prod_prod, symbolicMeasure,
      Measure.infinitePi_pi _ (fun n _ ↦ ht (Sum.inr n))]
    have hprod_split :
        ∏ x ∈ s, ν (t x) =
          (if Sum.inl () ∈ s then ν (t (Sum.inl ())) else 1) *
            ∏ n ∈ s.preimage Sum.inr (Sum.inr_injective.injOn), ν (t (Sum.inr n)) := by
      classical
      by_cases h0 : Sum.inl () ∈ s
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0)), ← Finset.mul_prod_erase s _ h0]
        congr 1
        refine (Finset.prod_nbij' (fun n : ℕ ↦ (Sum.inr n : Unit ⊕ ℕ))
          (fun x : Unit ⊕ ℕ ↦ match x with | Sum.inl () => 0 | Sum.inr n => n)
          (fun n hn ↦ Finset.mem_erase.mpr ⟨by simp, Finset.mem_preimage.mp hn⟩)
          (fun x hx ↦ by
            obtain ⟨hxne, hxs⟩ := Finset.mem_erase.mp hx
            rcases x with ⟨⟩ | n
            · exact False.elim (hxne rfl)
            · exact Finset.mem_preimage.mpr hxs)
          (fun _ _ ↦ rfl)
          (fun x hx ↦ by
            obtain ⟨hxne, _⟩ := Finset.mem_erase.mp hx
            rcases x with ⟨⟩ | n
            · exact False.elim (hxne rfl)
            · rfl)
          (fun _ _ ↦ rfl)).symm
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h)), one_mul]
        refine (Finset.prod_nbij' (fun n : ℕ ↦ (Sum.inr n : Unit ⊕ ℕ))
          (fun x : Unit ⊕ ℕ ↦ match x with | Sum.inl () => 0 | Sum.inr n => n)
          (fun n hn ↦ Finset.mem_preimage.mp hn)
          (fun x hx ↦ by
            rcases x with ⟨⟩ | n
            · exact False.elim (h0 hx)
            · exact Finset.mem_preimage.mpr hx)
          (fun _ _ ↦ rfl)
          (fun x hx ↦ by
            rcases x with ⟨⟩ | n
            · exact False.elim (h0 hx)
            · rfl)
          (fun _ _ ↦ rfl)).symm
    rw [hprod_split]
    congr 1
    split_ifs <;> simp
  have hcomp : (fun p : Fin (b + 2) × (ℕ → Fin (b + 2)) ↦ addrCons p.1 p.2) =
      (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ Fin (b + 2)) e) ∘ ψ := by
    ext ⟨i, ω⟩ n
    cases n <;> rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) hψ_meas, hψ_map]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ ν) e

/-- Self-similarity integral identity for $\mu$ (`eq:selfsimilarmeasure`):
$\int_{K_b} \varphi \, d\mu = \frac{1}{b + 2} \sum_{i=1}^{b+2} \int_{K_b} (\varphi \circ
\overline{F}_i)\,d\mu$. -/
theorem selfSimilarMeasure_integral {b : ℕ} (hb : 1 ≤ b)
    {φ : BubbleDiamondFractal b → ℝ} (hφm : Measurable φ)
    (hφ : Integrable φ (selfSimilarMeasure b)) :
    ∫ x, φ x ∂(selfSimilarMeasure b) =
      (1 / (b + 2 : ℝ)) *
        ∑ i : Fin (b + 2), ∫ x, φ (fractalCellMap b i x) ∂(selfSimilarMeasure b) := by
  have hmeas_pi : AEMeasurable (codingMap b) (symbolicMeasure b) :=
    (continuous_codingMap hb).aemeasurable
  have hmeas_cons : Measurable (fun p : Fin (b + 2) × (ℕ → Fin (b + 2)) ↦ addrCons p.1 p.2) := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    cases n with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
  have hmap_eq : Measure.map (fun p : Fin (b + 2) × (ℕ → Fin (b + 2)) ↦ addrCons p.1 p.2)
      ((cellUniformPMF b).toMeasure.prod (symbolicMeasure b)) = symbolicMeasure b :=
    symbolicMeasure_map_addrCons b
  have hint_sym : Integrable (φ ∘ codingMap b) (symbolicMeasure b) :=
    hφ.comp_aemeasurable hmeas_pi
  have hint_prod : Integrable (fun p : Fin (b + 2) × (ℕ → Fin (b + 2)) ↦
      φ (codingMap b (addrCons p.1 p.2)))
      ((cellUniformPMF b).toMeasure.prod (symbolicMeasure b)) := by
    have hcomp : (fun p : Fin (b + 2) × (ℕ → Fin (b + 2)) ↦ φ (codingMap b (addrCons p.1 p.2))) =
        (φ ∘ codingMap b) ∘ (fun p ↦ addrCons p.1 p.2) := rfl
    rw [hcomp]
    refine (integrable_map_measure ?_ hmeas_cons.aemeasurable).mp ?_
    · rw [hmap_eq]; exact hint_sym.aestronglyMeasurable
    · rw [hmap_eq]; exact hint_sym
  have hmap1 : ∫ x, φ x ∂(selfSimilarMeasure b) =
      ∫ ω, φ (codingMap b ω) ∂(symbolicMeasure b) :=
    integral_map hmeas_pi hφ.aestronglyMeasurable
  have hmap2 : ∫ ω, φ (codingMap b ω) ∂(symbolicMeasure b) =
      ∫ p, φ (codingMap b (addrCons p.1 p.2))
        ∂((cellUniformPMF b).toMeasure.prod (symbolicMeasure b)) := by
    conv_lhs => rw [← hmap_eq]
    refine integral_map hmeas_cons.aemeasurable ?_
    rw [hmap_eq]
    exact hint_sym.aestronglyMeasurable
  rw [hmap1, hmap2, integral_prod _ hint_prod]
  simp_rw [codingMap_addrCons hb]
  have hpmf : ∀ i : Fin (b + 2),
      ∫ ω, φ (fractalCellMap b i (codingMap b ω)) ∂(symbolicMeasure b) =
        ∫ x, φ (fractalCellMap b i x) ∂(selfSimilarMeasure b) := by
    intro i
    have haes : AEStronglyMeasurable (fun x ↦ φ (fractalCellMap b i x))
        (Measure.map (codingMap b) (symbolicMeasure b)) :=
      (hφm.comp (fractalCellMap_lipschitz hb i).continuous.measurable).aestronglyMeasurable
    change ∫ ω, φ (fractalCellMap b i (codingMap b ω)) ∂(symbolicMeasure b) =
      ∫ x, φ (fractalCellMap b i x) ∂(Measure.map (codingMap b) (symbolicMeasure b))
    exact (integral_map hmeas_pi haes).symm
  simp_rw [hpmf]
  rw [integral_fintype]
  · have hreal : ∀ i : Fin (b + 2),
        ((cellUniformPMF b).toMeasure.real {i}) = 1 / (b + 2 : ℝ) := by
      intro i
      have hpmf_i : cellUniformPMF b i = ((↑(b + 2) : ENNReal))⁻¹ := PMF.ofFintype_apply _ i
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i), hpmf_i,
        ENNReal.toReal_inv, Nat.cast_add, Nat.cast_ofNat,
        ENNReal.toReal_add (ENNReal.natCast_ne_top b) (ENNReal.ofNat_ne_top),
        ENNReal.toReal_natCast, ENNReal.toReal_ofNat, one_div]
    simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum]
  · exact Integrable.of_finite

/-- Continuous functions on $K_b$ are $\mu$-integrable and satisfy the self-similarity
integral identity. -/
theorem selfSimilarMeasure_integral_continuous {b : ℕ} (hb : 1 ≤ b)
    (φ : C(BubbleDiamondFractal b, ℝ)) :
    ∫ x, φ x ∂(selfSimilarMeasure b) =
      (1 / (b + 2 : ℝ)) *
        ∑ i : Fin (b + 2), ∫ x, φ (fractalCellMap b i x) ∂(selfSimilarMeasure b) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  exact selfSimilarMeasure_integral hb φ.continuous.measurable
    (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Iterated $m$-cell self-similarity integral identity for continuous functions on $K_b$. -/
theorem selfSimilarMeasure_word_integral {b : ℕ} (hb : 1 ≤ b)
    (φ : C(BubbleDiamondFractal b, ℝ)) :
    (m : ℕ) →
      ∫ x, φ x ∂(selfSimilarMeasure b) =
        ((1 / (b + 2 : ℝ)) ^ m) *
          ∑ w : Fin m → Fin (b + 2),
            ∫ x, φ (wordMap b (List.ofFn w) x) ∂(selfSimilarMeasure b)
  | 0 => by simp
  | m + 1 => by
      rw [selfSimilarMeasure_integral_continuous hb φ]
      have hstep : ∀ i : Fin (b + 2),
          ∫ x, φ (fractalCellMap b i x) ∂(selfSimilarMeasure b) =
            ((1 / (b + 2 : ℝ)) ^ m) *
              ∑ w : Fin m → Fin (b + 2),
                ∫ x, φ (fractalCellMap b i (wordMap b (List.ofFn w) x))
                  ∂(selfSimilarMeasure b) := by
        intro i
        let ψ : C(BubbleDiamondFractal b, ℝ) :=
          ⟨fun x ↦ φ (fractalCellMap b i x),
            φ.continuous.comp (fractalCellMap_lipschitz hb i).continuous⟩
        exact selfSimilarMeasure_word_integral hb ψ m
      simp_rw [hstep, ← Finset.mul_sum, ← mul_assoc, ← pow_succ']
      congr 1
      rw [← Fintype.sum_prod_type (f := fun p : Fin (b + 2) × (Fin m → Fin (b + 2)) ↦
        ∫ x, φ (fractalCellMap b p.1 (wordMap b (List.ofFn p.2) x)) ∂(selfSimilarMeasure b))]
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin (b + 2))
        (fun p ↦ ∫ x, φ (fractalCellMap b p.1 (wordMap b (List.ofFn p.2) x))
          ∂(selfSimilarMeasure b))
        (fun w ↦ ∫ x, φ (wordMap b (List.ofFn w) x) ∂(selfSimilarMeasure b))
        fun ⟨i, w⟩ ↦ ?_
      congr 1
      ext x
      congr 1
      rw [List.ofFn_succ]
      rfl

/-- Uniform continuity on $V_*$ of any finite-energy function $f \in \mathrm{dom}\,\mathcal{E}$. -/
theorem uniformContinuous_of_hasFiniteEnergy {b : ℕ} (hb : 1 ≤ b)
    {f : BDVertexStar b → ℝ} (hf : HasFiniteEnergy b f) :
    UniformContinuous f := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_
  let E := graphEnergy b f
  have hE : 0 ≤ E := graphEnergy_nonneg hb f
  refine ⟨ε ^ 2 / (E + 1), by positivity, fun p q hpq ↦ ?_⟩
  have hspec := resistanceDist_spec hb p q hf
  have hlt : dist p q * E < ε ^ 2 := by
    calc
      dist p q * E ≤ dist p q * (E + 1) := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
      _ < (ε ^ 2 / (E + 1)) * (E + 1) := mul_lt_mul_of_pos_right hpq (by linarith)
      _ = ε ^ 2 := div_mul_cancel₀ _ (by linarith)
  have hsq : |f p - f q| ^ 2 < ε ^ 2 := by
    rw [sq_abs]
    exact hspec.trans_lt hlt
  rw [Real.dist_eq]
  nlinarith [abs_nonneg (f p - f q)]

/-- Continuous extension of a finite-energy function $f : V_* \to \mathbb{R}$ to $K_b$. -/
def extendFractal (b : ℕ) (f : BDVertexStar b → ℝ) : BubbleDiamondFractal b → ℝ :=
  UniformSpace.Completion.extension f

theorem continuous_extendFractal (b : ℕ) (f : BDVertexStar b → ℝ) :
    Continuous (extendFractal b f) :=
  UniformSpace.Completion.continuous_extension

theorem extendFractal_coe {b : ℕ} (hb : 1 ≤ b)
    {f : BDVertexStar b → ℝ} (hf : HasFiniteEnergy b f) (p : BDVertexStar b) :
    extendFractal b f (p : BubbleDiamondFractal b) = f p :=
  UniformSpace.Completion.extension_coe (uniformContinuous_of_hasFiniteEnergy hb hf) p

/-- Additivity of one-step harmonic extension. -/
theorem cellHarmonicExt_add (b : ℕ) : (ℓ : ℕ) → ∀ (f g : BDVertex b ℓ → ℝ) (v : BDVertex b (ℓ + 1)),
    cellHarmonicExt b ℓ (fun x ↦ f x + g x) v =
      cellHarmonicExt b ℓ f v + cellHarmonicExt b ℓ g v
  | 0, f, g, v => by
      refine Quotient.inductionOn v fun ⟨i, z⟩ ↦ ?_
      change (let w := if z = q1Vertex b 0 then cellLeftWeight b i else cellRightWeight b i
              w.1 * (f (q1Vertex b 0) + g (q1Vertex b 0)) +
                w.2 * (f (q2Vertex b 0) + g (q2Vertex b 0))) =
        (let w := if z = q1Vertex b 0 then cellLeftWeight b i else cellRightWeight b i
         w.1 * f (q1Vertex b 0) + w.2 * f (q2Vertex b 0)) +
        (let w := if z = q1Vertex b 0 then cellLeftWeight b i else cellRightWeight b i
         w.1 * g (q1Vertex b 0) + w.2 * g (q2Vertex b 0))
      dsimp only
      ring
  | k + 1, f, g, v => by
      refine Quotient.inductionOn v fun ⟨i, z⟩ ↦ ?_
      change cellHarmonicExt b k ((fun x ↦ f x + g x) ∘ cellMap b k i) z =
        cellHarmonicExt b k (f ∘ cellMap b k i) z + cellHarmonicExt b k (g ∘ cellMap b k i) z
      exact cellHarmonicExt_add b k (f ∘ cellMap b k i) (g ∘ cellMap b k i) z

/-- Constant preservation of one-step harmonic extension. -/
theorem cellHarmonicExt_const (b : ℕ) : (ℓ : ℕ) → ∀ (c : ℝ) (v : BDVertex b (ℓ + 1)),
    cellHarmonicExt b ℓ (fun _ ↦ c) v = c
  | 0, c, v => by
      refine Quotient.inductionOn v fun ⟨i, z⟩ ↦ ?_
      change (let w := if z = q1Vertex b 0 then cellLeftWeight b i else cellRightWeight b i
              w.1 * c + w.2 * c) = c
      have hw : ∀ p : ℝ × ℝ, p = cellLeftWeight b i ∨ p = cellRightWeight b i →
          p.1 * c + p.2 * c = c := by
        rintro p (rfl | rfl)
        · rw [cellLeftWeight_def, renormConst_def]
          split_ifs <;> · field_simp; ring
        · rw [cellRightWeight_def, renormConst_def]
          split_ifs <;> · field_simp; ring
      split_ifs with hz
      · exact hw _ (Or.inl rfl)
      · exact hw _ (Or.inr rfl)
  | k + 1, c, v => by
      refine Quotient.inductionOn v fun ⟨i, z⟩ ↦ ?_
      change cellHarmonicExt b k (fun _ ↦ c) z = c
      exact cellHarmonicExt_const b k c z

/-- Level-$m$ piecewise harmonic tent function $\psi_x^{(m)} : K_b \to \mathbb{R}$ associated to
a vertex $x \in V_m$. -/
def tentFunction (b m : ℕ) (x : BDVertex b m) : BubbleDiamondFractal b → ℝ :=
  extendFractal b (harmonicExtStar b m (fun y ↦ if y = x then 1 else 0))

theorem tentFunction_def (b m : ℕ) (x : BDVertex b m) :
    tentFunction b m x =
      extendFractal b (harmonicExtStar b m (fun y ↦ if y = x then 1 else 0)) := rfl

theorem tentFunction_continuous (b m : ℕ) (x : BDVertex b m) :
    Continuous (tentFunction b m x) :=
  continuous_extendFractal b _

theorem tentFunction_toVertexStar {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (x y : BDVertex b m) :
    tentFunction b m x (toVertexStar b m y : BubbleDiamondFractal b) =
      if y = x then 1 else 0 := by
  unfold tentFunction
  rw [extendFractal_coe hb (graphEnergy_harmonicExtStar hb m _).1,
    harmonicExtStar_toVertexStar]

/-- Fundamental harmonic basis function $f_{01} : K_b \to \mathbb{R}$
with $f_{01}(q_1) = 1$ and $f_{01}(q_2) = 0$. -/
def harmonicBasis01 (b : ℕ) : BubbleDiamondFractal b → ℝ :=
  tentFunction b 0 (q1Vertex b 0)

theorem harmonicBasis01_def (b : ℕ) :
    harmonicBasis01 b = tentFunction b 0 (q1Vertex b 0) := rfl

/-- Fundamental harmonic basis function $f_{02} : K_b \to \mathbb{R}$
with $f_{02}(q_1) = 0$ and $f_{02}(q_2) = 1$. -/
def harmonicBasis02 (b : ℕ) : BubbleDiamondFractal b → ℝ :=
  tentFunction b 0 (q2Vertex b 0)

theorem harmonicBasis02_def (b : ℕ) :
    harmonicBasis02 b = tentFunction b 0 (q2Vertex b 0) := rfl

theorem harmonicBasis01_add_02 {b : ℕ} (hb : 1 ≤ b) (p : BubbleDiamondFractal b) :
    harmonicBasis01 b p + harmonicBasis02 b p = 1 := by
  have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
  have hcont : Continuous (fun z ↦ harmonicBasis01 b z + harmonicBasis02 b z) :=
    (tentFunction_continuous b 0 _).add (tentFunction_continuous b 0 _)
  have heq : (fun z ↦ harmonicBasis01 b z + harmonicBasis02 b z) =
      Function.const (BubbleDiamondFractal b) 1 := by
    refine hdense.equalizer hcont continuous_const (funext fun q ↦ ?_)
    refine Quotient.inductionOn q fun ⟨ℓ, v⟩ ↦ ?_
    dsimp only [Function.comp_apply, Function.const_apply]
    unfold harmonicBasis01 harmonicBasis02 tentFunction
    rw [extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1,
      extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1]
    change harmonicExtStar b 0 _ (toVertexStar b ℓ v) +
      harmonicExtStar b 0 _ (toVertexStar b ℓ v) = 1
    have hcomp1 := congrFun (harmonicExtStar_toVertexStar_ge b 0 ℓ (Nat.zero_le ℓ)
      (fun y ↦ if y = q1Vertex b 0 then 1 else 0)) v
    have hcomp2 := congrFun (harmonicExtStar_toVertexStar_ge b 0 ℓ (Nat.zero_le ℓ)
      (fun y ↦ if y = q2Vertex b 0 then 1 else 0)) v
    dsimp only [Function.comp_apply] at hcomp1 hcomp2
    rw [hcomp1, hcomp2]
    have hlin : ∀ (k : ℕ) (hk : 0 ≤ k) (u : BDVertex b k),
        harmonicExtLe b 0 k hk (fun y ↦ if y = q1Vertex b 0 then 1 else 0) u +
          harmonicExtLe b 0 k hk (fun y ↦ if y = q2Vertex b 0 then 1 else 0) u = 1 := by
      intro k hk
      induction k with
      | zero =>
          intro u
          simp only [harmonicExtLe_refl]
          fin_cases u
          · change (if q1Vertex b 0 = q1Vertex b 0 then (1 : ℝ) else 0) +
              (if q1Vertex b 0 = q2Vertex b 0 then (1 : ℝ) else 0) = 1
            simp only [↓reduceIte, q1Vertex_ne_q2Vertex b 0, add_zero]
          · change (if q2Vertex b 0 = q1Vertex b 0 then (1 : ℝ) else 0) +
              (if q2Vertex b 0 = q2Vertex b 0 then (1 : ℝ) else 0) = 1
            simp only [↓reduceIte, (q1Vertex_ne_q2Vertex b 0).symm, zero_add]
      | succ k ih =>
          intro u
          rw [harmonicExtLe_succ_right b 0 k (Nat.zero_le k) hk,
            harmonicExtLe_succ_right b 0 k (Nat.zero_le k) hk,
            ← cellHarmonicExt_add]
          have hfn : (fun x ↦
              harmonicExtLe b 0 k (Nat.zero_le k) (fun y ↦ if y = q1Vertex b 0 then 1 else 0) x +
              harmonicExtLe b 0 k (Nat.zero_le k) (fun y ↦ if y = q2Vertex b 0 then 1 else 0) x) =
              fun _ ↦ 1 := funext (ih (Nat.zero_le k))
          rw [hfn, cellHarmonicExt_const]
    exact hlin ℓ (Nat.zero_le ℓ) v
  exact congrFun heq p

end Papers.arxiv_2411_16881
