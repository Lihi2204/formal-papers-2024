module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.ExamplesNonConvex

/-!
# Section 5.3 (Part 1): Triangle-Cutout Domain, ODEs, Integral System, and Marginals

This module formalizes the analytic core of Section 5.3 (`6v_perm4.tex:1294-1348`) of
Gorin–Kenyon (`arXiv:2408.14446`) using standard Lean axioms:

1. **Domain and 1D factorization (`6v_perm4.tex:1296-1319`)**:
   the triangle-cutout domain `U = {(x, y) ∈ [0, 1]² | a x + b y ≥ 1}` for `a, b > 1`
   (`a ≠ b`), the factors `λ(x)` (`triangleLam`) and `μ(y)` (`triangleMu`), the 5-piece
   explicit formula `g(x, y)` (`triangleDensity`, `6v_perm4.tex:1333-1348`), and its exact
   factorization `g(x, y) = λ(x) μ(y) 1_{a x + b y ≥ 1}` on `[0, 1]²`.
2. **Differential equations (`6v_perm4.tex:1321-1331`)**:
   first-order coupled ODEs `(f2)` and `(g2)`, decoupled third-degree ODE
   `(λ' / λ²)' = -(b / a) (λ')² / λ³`, and logarithmic ODE `F''(x) = (1 - b / a) F'(x)²`.
3. **Integral equations `(la)`–`(mu2)` and uniform marginals (`6v_perm4.tex:1305, 1315-1318`)**:
   closed-form evaluation of the coupled integral system and proof that `triangleDensity a b`
   has uniform horizontal and vertical marginals on `[0, 1]`, positive active-region bounds,
   and Borel measurability.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 1. Domain, 1D Factors, Primitive, and 5-Piece Density (`6v_perm4.tex:1296-1348`) -/

/-- Forbidden triangle `{p ∈ [0, 1]² | a p.1 + b p.2 < 1}` (`6v_perm4.tex:1296-1304`). -/
def triangleForbiddenSet (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧ a * p.1 + b * p.2 < 1}

/-- Active region `U = {p ∈ [0, 1]² | 1 ≤ a p.1 + b p.2}` (`6v_perm4.tex:1296-1309`). -/
def triangleActiveSet (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ a * p.1 + b * p.2}

/-- Height functions whose associated permuton puts zero mass on `triangleForbiddenSet a b`
(`6v_perm4.tex:1303-1306`). -/
def triangleRestrictedHeightSet (a b : ℝ) : Set HeightFun :=
  {h : HeightFun | h.toPermuton.toMeasure (triangleForbiddenSet a b) = 0}

/-- Constant plateau value `c₁ = (a / (a - 1)) ^ (a / (a - b))` (`6v_perm4.tex:1311, 1345`). -/
def triangleConst (a b : ℝ) : ℝ :=
  (a / (a - 1)) ^ (a / (a - b))

/-- Linear base `(a - b) x + b - 1` appearing in `λ(x)` (`6v_perm4.tex:1330-1345`). -/
def triangleLin (a b x : ℝ) : ℝ :=
  (a - b) * x + b - 1

lemma triangleLin_eq (a b : ℝ) : triangleLin a b = fun x ↦ (a - b) * x + b - 1 := rfl

/-- Horizontal factor `λ(x)` in `g(x, y) = λ(x) μ(y) 1_{a x + b y ≥ 1}`
(`6v_perm4.tex:1309-1312`):
equals `b ^ (a / (a - b)) ((a - b) x + b - 1) ^ (a / (b - a))` on `x ≤ 1 / a` and `c₁` on
`x > 1 / a`. -/
def triangleLam (a b x : ℝ) : ℝ :=
  if x ≤ 1 / a then b ^ (a / (a - b)) * (triangleLin a b x) ^ (a / (b - a))
  else triangleConst a b

/-- Vertical factor `μ(y)` obtained from `λ` by reversing `(a, b)` (`6v_perm4.tex:1331`). -/
def triangleMu (a b y : ℝ) : ℝ :=
  triangleLam b a y

lemma triangleMu_def (a b y : ℝ) : triangleMu a b y = triangleLam b a y := rfl

lemma mem_triangleRestrictedHeightSet {a b : ℝ} {h : HeightFun} :
    h ∈ triangleRestrictedHeightSet a b ↔
      h.toPermuton.toMeasure (triangleForbiddenSet a b) = 0 :=
  Iff.rfl

/-- Explicit antiderivative of `triangleLam a b` on `[0, 1 / a]`. -/
def trianglePrim (a b x : ℝ) : ℝ :=
  -(1 / b) * b ^ (a / (a - b)) * (triangleLin a b x) ^ (b / (b - a))

/-- Logarithmic potential `F(x) = log λ(x)` (`6v_perm4.tex:1327-1330`). -/
def triangleLogLam (a b x : ℝ) : ℝ :=
  Real.log (triangleLam a b x)

/-- Explicit 5-piece maximizing permuton density `g(x, y)` on `[0, 1]²` (`6v_perm4.tex:1333-1348`),
extended by `0` outside `[0, 1]²`. -/
def triangleDensity (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 then
    let x := p.1
    let y := p.2
    if a * x + b * y < 1 then 0
    else if x ≤ 1 / a ∧ 1 / b < y then
      b * (b - 1) ^ (b / (a - b)) * ((a - b) * x + b - 1) ^ (a / (b - a))
    else if 1 / a < x ∧ y ≤ 1 / b then
      a * (a - 1) ^ (a / (b - a)) * ((b - a) * y + a - 1) ^ (b / (a - b))
    else if x ≤ 1 / a ∧ y ≤ 1 / b then
      b ^ (a / (a - b)) * a ^ (b / (b - a)) *
        ((a - b) * x + b - 1) ^ (a / (b - a)) *
        ((b - a) * y + a - 1) ^ (b / (a - b))
    else
      (b / (b - 1)) ^ (b / (b - a)) * (a / (a - 1)) ^ (a / (a - b))
  else 0

private lemma eq_of_pos_of_log_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hlog : Real.log u = Real.log v) : u = v := by
  rw [← Real.exp_log hu, ← Real.exp_log hv, hlog]

lemma measurableSet_triangleForbiddenSet (a b : ℝ) :
    MeasurableSet (triangleForbiddenSet a b) :=
  (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_lt
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
      measurable_const)

lemma measurableSet_triangleActiveSet (a b : ℝ) :
    MeasurableSet (triangleActiveSet a b) :=
  (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_le measurable_const
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))

/-- Strict positivity of `(a - b) x + b - 1` across `x ∈ [0, 1 / a]` when `a, b > 1`. -/
lemma triangleLin_pos {a b x : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / a)) :
    0 < triangleLin a b x := by
  have ha0 : 0 < a := by linarith
  have hax_le : a * x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hx.2 ha0.le
    rwa [mul_one_div_cancel ha0.ne'] at h
  have hax_nn : 0 ≤ a * x := mul_nonneg ha0.le hx.1
  let m := min (b - 1) (b * (a - 1) / a)
  have hm_pos : 0 < m := lt_min (by linarith) (div_pos (mul_pos (by linarith) (by linarith)) ha0)
  have hconv : triangleLin a b x =
      (1 - a * x) * (b - 1) + (a * x) * (b * (a - 1) / a) := by
    dsimp [triangleLin]; field_simp [ha0.ne']; ring
  have hge : m ≤ triangleLin a b x := by
    rw [hconv]
    calc m = (1 - a * x) * m + (a * x) * m := by ring
      _ ≤ (1 - a * x) * (b - 1) + (a * x) * (b * (a - 1) / a) :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hax_nn)
  exact hm_pos.trans_le hge

lemma triangleConst_pos {a : ℝ} (ha : 1 < a) (b : ℝ) : 0 < triangleConst a b :=
  Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

/-- Matching at the breakpoint `x = 1 / a`: the power branch of `triangleLam` equals
`triangleConst a b`. -/
lemma triangleLam_breakpoint {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) :
    b ^ (a / (a - b)) * (triangleLin a b (1 / a)) ^ (a / (b - a)) = triangleConst a b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hlin : triangleLin a b (1 / a) = b * (a - 1) / a := by
    dsimp [triangleLin]; field_simp [ha0.ne']; ring
  have hlin_pos : 0 < b * (a - 1) / a := div_pos (mul_pos hb0 ha1) ha0
  rw [hlin]
  refine eq_of_pos_of_log_eq
    (mul_pos (Real.rpow_pos_of_pos hb0 _) (Real.rpow_pos_of_pos hlin_pos _))
    (triangleConst_pos ha b) ?_
  dsimp [triangleConst]
  rw [Real.log_mul (Real.rpow_pos_of_pos hb0 _).ne' (Real.rpow_pos_of_pos hlin_pos _).ne',
    Real.log_rpow hb0, Real.log_rpow hlin_pos,
    Real.log_div (mul_pos hb0 ha1).ne' ha0.ne', Real.log_mul hb0.ne' ha1.ne',
    Real.log_rpow (div_pos ha0 ha1), Real.log_div ha0.ne' ha1.ne']
  field_simp [hab_ne, hba_ne]
  ring

lemma triangleLam_pos {a b x : ℝ} (ha : 1 < a) (hb : 1 < b) (hx : 0 ≤ x) :
    0 < triangleLam a b x := by
  dsimp [triangleLam]
  split_ifs with hle
  · exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (triangleLin_pos ha hb ⟨hx, hle⟩) _)
  · exact triangleConst_pos ha b

lemma continuousAt_triangleLam {a b x : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    (hx : 0 ≤ x) : ContinuousAt (triangleLam a b) x := by
  let f₁ : ℝ → ℝ := fun s ↦ b ^ (a / (a - b)) * (triangleLin a b s) ^ (a / (b - a))
  have hf₁_cont : ∀ s, 0 ≤ s → s ≤ 1 / a → ContinuousAt f₁ s := fun s hs0 hs1 ↦ by
    have hlin_pos : 0 < triangleLin a b s := triangleLin_pos ha hb ⟨hs0, hs1⟩
    have hlin_cont : ContinuousAt (triangleLin a b) s := by
      rw [triangleLin_eq]; fun_prop
    exact continuousAt_const.mul (hlin_cont.rpow_const (Or.inl hlin_pos.ne'))
  rcases lt_trichotomy x (1 / a) with hlt | rfl | hgt
  · refine (hf₁_cont x hx hlt.le).congr (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hlt) ?_)
    intro s hs; dsimp [triangleLam, f₁]; rw [ite_eq_left (le_of_lt hs)]
  · have ha0 : 0 ≤ 1 / a := by positivity
    have hval : triangleLam a b (1 / a) = triangleConst a b := by
      dsimp [triangleLam]; rw [ite_eq_left le_rfl]; exact triangleLam_breakpoint ha hb hab
    rw [ContinuousAt, hval, Filter.tendsto_def]
    intro V hV
    have h1 : f₁ ⁻¹' V ∈ 𝓝 (1 / a) := by
      have ht := (hf₁_cont (1 / a) ha0 le_rfl).tendsto
      rw [show f₁ (1 / a) = triangleConst a b from triangleLam_breakpoint ha hb hab] at ht
      exact ht hV
    have h2 : triangleConst a b ∈ V := mem_of_mem_nhds hV
    filter_upwards [h1] with s hs
    change triangleLam a b s ∈ V
    dsimp [triangleLam]
    split_ifs
    · exact hs
    · exact h2
  · have hconst : ContinuousAt (fun _ : ℝ ↦ triangleConst a b) x := continuousAt_const
    refine hconst.congr (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt) ?_)
    intro s hs; dsimp [triangleLam]; rw [ite_eq_right (not_le.mpr hs)]

lemma continuousOn_triangleLam {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) :
    ContinuousOn (triangleLam a b) (Set.Icc 0 1) :=
  fun _ hx ↦ (continuousAt_triangleLam ha hb hab hx.1).continuousWithinAt

/-- Pointwise factorization `g(x, y) = λ(x) μ(y) 1_{(x, y) ∈ U}` everywhere on `ℝ × ℝ`
(`6v_perm4.tex:1309, 1333-1348`). -/
theorem triangleDensity_eq_factorization {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    (p : ℝ × ℝ) :
    triangleDensity a b p =
      (triangleActiveSet a b).indicator
        (fun q ↦ triangleLam a b q.1 * triangleMu a b q.2) p := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hconst_b : b ^ (a / (a - b)) * triangleConst b a = b * (b - 1) ^ (b / (a - b)) := by
    refine eq_of_pos_of_log_eq
      (mul_pos (Real.rpow_pos_of_pos hb0 _) (triangleConst_pos hb a))
      (mul_pos hb0 (Real.rpow_pos_of_pos hb1 _)) ?_
    rw [Real.log_mul (Real.rpow_pos_of_pos hb0 _).ne' (triangleConst_pos hb a).ne',
      Real.log_mul hb0.ne' (Real.rpow_pos_of_pos hb1 _).ne']
    dsimp [triangleConst]
    rw [Real.log_rpow hb0, Real.log_rpow (div_pos hb0 hb1), Real.log_div hb0.ne' hb1.ne',
      Real.log_rpow hb1]
    field_simp [hab_ne, hba_ne]; ring
  have hconst_a : triangleConst a b * a ^ (b / (b - a)) = a * (a - 1) ^ (a / (b - a)) := by
    refine eq_of_pos_of_log_eq
      (mul_pos (triangleConst_pos ha b) (Real.rpow_pos_of_pos ha0 _))
      (mul_pos ha0 (Real.rpow_pos_of_pos ha1 _)) ?_
    rw [Real.log_mul (triangleConst_pos ha b).ne' (Real.rpow_pos_of_pos ha0 _).ne',
      Real.log_mul ha0.ne' (Real.rpow_pos_of_pos ha1 _).ne']
    dsimp [triangleConst]
    rw [Real.log_rpow (div_pos ha0 ha1), Real.log_div ha0.ne' ha1.ne',
      Real.log_rpow ha0, Real.log_rpow ha1]
    field_simp [hab_ne, hba_ne]; ring
  by_cases hsq : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  · rcases p with ⟨x, y⟩
    by_cases hlt : a * x + b * y < 1
    · have hnot : (x, y) ∉ triangleActiveSet a b := fun h ↦ not_le_of_gt hlt h.2
      rw [Set.indicator_of_notMem hnot]
      dsimp [triangleDensity]
      rw [ite_eq_left hsq, ite_eq_left hlt]
    · have hge : 1 ≤ a * x + b * y := not_lt.mp hlt
      have hact : (x, y) ∈ triangleActiveSet a b := ⟨hsq, hge⟩
      rw [Set.indicator_of_mem hact]
      dsimp [triangleDensity, triangleMu, triangleLam, triangleLin]
      rw [ite_eq_left hsq, ite_eq_right hlt]
      by_cases hx : x ≤ 1 / a
      · by_cases hy : y ≤ 1 / b
        · have hc1 : ¬ (x ≤ 1 / a ∧ 1 / b < y) := fun h ↦ not_lt_of_ge hy h.2
          have hc2 : ¬ (1 / a < x ∧ y ≤ 1 / b) := fun h ↦ not_lt_of_ge hx h.1
          rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left ⟨hx, hy⟩,
            ite_eq_left hx, ite_eq_left hy]
          ring
        · have hy' : 1 / b < y := not_le.mp hy
          rw [ite_eq_left ⟨hx, hy'⟩, ite_eq_left hx, ite_eq_right hy]
          calc b * (b - 1) ^ (b / (a - b)) * ((a - b) * x + b - 1) ^ (a / (b - a))
              = (b ^ (a / (a - b)) * triangleConst b a) *
                  ((a - b) * x + b - 1) ^ (a / (b - a)) := by rw [hconst_b]
            _ = b ^ (a / (a - b)) * ((a - b) * x + b - 1) ^ (a / (b - a)) *
                  triangleConst b a := by ring
      · have hx' : 1 / a < x := not_le.mp hx
        by_cases hy : y ≤ 1 / b
        · have hc1 : ¬ (x ≤ 1 / a ∧ 1 / b < y) := fun h ↦ hx h.1
          rw [ite_eq_right hc1, ite_eq_left ⟨hx', hy⟩, ite_eq_right hx, ite_eq_left hy]
          calc a * (a - 1) ^ (a / (b - a)) * ((b - a) * y + a - 1) ^ (b / (a - b))
              = (triangleConst a b * a ^ (b / (b - a))) *
                  ((b - a) * y + a - 1) ^ (b / (a - b)) := by rw [hconst_a]
            _ = triangleConst a b *
                  (a ^ (b / (b - a)) * ((b - a) * y + a - 1) ^ (b / (a - b))) := by ring
        · have hc1 : ¬ (x ≤ 1 / a ∧ 1 / b < y) := fun h ↦ hx h.1
          have hc2 : ¬ (1 / a < x ∧ y ≤ 1 / b) := fun h ↦ hy h.2
          have hc3 : ¬ (x ≤ 1 / a ∧ y ≤ 1 / b) := fun h ↦ hx h.1
          rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3,
            ite_eq_right hx, ite_eq_right hy]
          dsimp [triangleConst]; ring
  · have hnot : p ∉ triangleActiveSet a b := fun h ↦ hsq h.1
    rw [Set.indicator_of_notMem hnot]
    dsimp [triangleDensity]
    rw [ite_eq_right hsq]

/-- Exact `(a, b) ↔ (b, a)` and `(x, y) ↔ (y, x)` symmetry of `triangleDensity`. -/
lemma triangleDensity_swap {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) (x y : ℝ) :
    triangleDensity a b (x, y) = triangleDensity b a (y, x) := by
  rw [triangleDensity_eq_factorization ha hb hab, triangleDensity_eq_factorization hb ha hab.symm]
  have hmem : (x, y) ∈ triangleActiveSet a b ↔ (y, x) ∈ triangleActiveSet b a := by
    dsimp [triangleActiveSet, Set.mem_prod]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h2, h1⟩, by linarith⟩
  by_cases h : (x, y) ∈ triangleActiveSet a b
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h)]
    dsimp [triangleMu]; ring
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' ↦ h (hmem.mpr h'))]

/-- Explicit 5-branch evaluations on `[0, 1]²` matching `6v_perm4.tex:1333-1348` verbatim. -/
theorem triangleDensity_five_branches {a b x y : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (x < 1 / a ∧ 1 / b < y →
      triangleDensity a b (x, y) =
        b * (b - 1) ^ (b / (a - b)) * ((a - b) * x + b - 1) ^ (a / (b - a))) ∧
    (1 / a < x ∧ y < 1 / b →
      triangleDensity a b (x, y) =
        a * (a - 1) ^ (a / (b - a)) * ((b - a) * y + a - 1) ^ (b / (a - b))) ∧
    (1 < a * x + b * y ∧ x < 1 / a ∧ y < 1 / b →
      triangleDensity a b (x, y) =
        b ^ (a / (a - b)) * a ^ (b / (b - a)) *
          ((a - b) * x + b - 1) ^ (a / (b - a)) *
          ((b - a) * y + a - 1) ^ (b / (a - b))) ∧
    (1 / a < x ∧ 1 / b < y →
      triangleDensity a b (x, y) =
        (b / (b - 1)) ^ (b / (b - a)) * (a / (a - 1)) ^ (a / (a - b))) ∧
    (a * x + b * y < 1 → triangleDensity a b (x, y) = 0) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hsq : (x, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hx, hy⟩
  refine ⟨fun ⟨hx1, hy1⟩ ↦ ?_, fun ⟨hx1, hy1⟩ ↦ ?_, fun ⟨hgt, hx1, hy1⟩ ↦ ?_,
    fun ⟨hx1, hy1⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have hby : 1 < b * y := by
      have h := mul_lt_mul_of_pos_left hy1 hb0; rwa [mul_one_div_cancel hb0.ne'] at h
    have hge : ¬ (a * x + b * y < 1) := not_lt.mpr (by nlinarith [hx.1])
    dsimp [triangleDensity]; rw [ite_eq_left hsq, ite_eq_right hge, ite_eq_left ⟨hx1.le, hy1⟩]
  · have hax : 1 < a * x := by
      have h := mul_lt_mul_of_pos_left hx1 ha0; rwa [mul_one_div_cancel ha0.ne'] at h
    have hge : ¬ (a * x + b * y < 1) := not_lt.mpr (by nlinarith [hy.1])
    have hc1 : ¬ (x ≤ 1 / a ∧ 1 / b < y) := fun h ↦ not_lt_of_ge h.1 hx1
    dsimp [triangleDensity]
    rw [ite_eq_left hsq, ite_eq_right hge, ite_eq_right hc1, ite_eq_left ⟨hx1, hy1.le⟩]
  · have hge : ¬ (a * x + b * y < 1) := not_lt.mpr hgt.le
    have hc1 : ¬ (x ≤ 1 / a ∧ 1 / b < y) := fun h ↦ not_lt_of_ge hy1.le h.2
    have hc2 : ¬ (1 / a < x ∧ y ≤ 1 / b) := fun h ↦ not_lt_of_ge hx1.le h.1
    dsimp [triangleDensity]
    rw [ite_eq_left hsq, ite_eq_right hge, ite_eq_right hc1, ite_eq_right hc2,
      ite_eq_left ⟨hx1.le, hy1.le⟩]
  · have hax : 1 < a * x := by
      have h := mul_lt_mul_of_pos_left hx1 ha0; rwa [mul_one_div_cancel ha0.ne'] at h
    have hge : ¬ (a * x + b * y < 1) := not_lt.mpr (by nlinarith [hy.1])
    have hc1 : ¬ (x ≤ 1 / a ∧ 1 / b < y) := fun h ↦ not_lt_of_ge h.1 hx1
    have hc2 : ¬ (1 / a < x ∧ y ≤ 1 / b) := fun h ↦ not_lt_of_ge h.2 hy1
    have hc3 : ¬ (x ≤ 1 / a ∧ y ≤ 1 / b) := fun h ↦ not_lt_of_ge h.1 hx1
    dsimp [triangleDensity]
    rw [ite_eq_left hsq, ite_eq_right hge, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3]
  · dsimp [triangleDensity]; rw [ite_eq_left hsq, ite_eq_left hlt]

/-! ### 2. Differential Equations `(f2)`, `(g2)`, `L1326`, and `L1328` (`6v_perm4.tex:1321-1331`) -/

private lemma hasDerivAt_triangleLin_rpow {a b x : ℝ} (hpos : 0 < triangleLin a b x) (p : ℝ) :
    HasDerivAt (fun s ↦ (triangleLin a b s) ^ p)
      ((triangleLin a b x) ^ p * (p * (a - b) / triangleLin a b x)) x := by
  have hlin_cont : Continuous (triangleLin a b) := by rw [triangleLin_eq]; fun_prop
  have hopen : {s : ℝ | 0 < triangleLin a b s} ∈ 𝓝 x :=
    (isOpen_lt continuous_const hlin_cont).mem_nhds hpos
  have hd_lin : HasDerivAt (triangleLin a b) (a - b) x := by
    rw [triangleLin_eq]
    exact ((((hasDerivAt_id x).const_mul (a - b)).add_const b).sub_const 1).congr_deriv
      (by ring)
  have hd_exp : HasDerivAt (fun s ↦ Real.exp (Real.log (triangleLin a b s) * p))
      (Real.exp (Real.log (triangleLin a b x) * p) * (((a - b) / triangleLin a b x) * p)) x :=
    ((hd_lin.log hpos.ne').mul_const p).exp
  have heq : (fun s ↦ (triangleLin a b s) ^ p) =ᶠ[𝓝 x]
      fun s ↦ Real.exp (Real.log (triangleLin a b s) * p) := by
    filter_upwards [hopen] with s hs
    exact Real.rpow_def_of_pos hs p
  refine (hd_exp.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← Real.rpow_def_of_pos hpos p]
  ring

/-- Derivative of the primitive `trianglePrim a b` on `[0, 1 / a]`. -/
lemma hasDerivAt_trianglePrim {a b x : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / a)) :
    HasDerivAt (trianglePrim a b) (triangleLam a b x) x := by
  have hb0 : 0 < b := by linarith
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hpos : 0 < triangleLin a b x := triangleLin_pos ha hb hx
  have hd := (hasDerivAt_triangleLin_rpow hpos (b / (b - a))).const_mul
    (-(1 / b) * b ^ (a / (a - b)))
  have hfun : (fun s ↦ -(1 / b) * b ^ (a / (a - b)) * (triangleLin a b s) ^ (b / (b - a))) =
      trianglePrim a b := rfl
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  dsimp [triangleLam]
  rw [ite_eq_left hx.2]
  have hexp : b / (b - a) - 1 = a / (b - a) := by field_simp [hba_ne]; ring
  have hrpow : (triangleLin a b x) ^ (b / (b - a)) / triangleLin a b x =
      (triangleLin a b x) ^ (a / (b - a)) := by
    rw [← Real.rpow_sub_one hpos.ne', hexp]
  have hcoef : (b / (b - a)) * (a - b) = -b := by field_simp [hba_ne]; ring
  calc -(1 / b) * b ^ (a / (a - b)) *
        ((triangleLin a b x) ^ (b / (b - a)) *
          ((b / (b - a) * (a - b)) / triangleLin a b x))
      = -(1 / b) * b ^ (a / (a - b)) * (-b) *
          ((triangleLin a b x) ^ (b / (b - a)) / triangleLin a b x) := by rw [hcoef]; ring
    _ = b ^ (a / (a - b)) * (triangleLin a b x) ^ (a / (b - a)) := by
        rw [hrpow]; field_simp [hb0.ne']

/-- Derivative of `triangleLam a b` on `[0, 1 / a)`. -/
lemma hasDerivAt_triangleLam {a b x : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    (hx0 : 0 ≤ x) (hx1 : x < 1 / a) :
    HasDerivAt (triangleLam a b) (triangleLam a b x * (-a / triangleLin a b x)) x := by
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hpos : 0 < triangleLin a b x := triangleLin_pos ha hb ⟨hx0, hx1.le⟩
  have hd := (hasDerivAt_triangleLin_rpow hpos (a / (b - a))).const_mul (b ^ (a / (a - b)))
  have heq : triangleLam a b =ᶠ[𝓝 x]
      fun s ↦ b ^ (a / (a - b)) * (triangleLin a b s) ^ (a / (b - a)) := by
    filter_upwards [isOpen_Iio.mem_nhds hx1] with s hs
    dsimp [triangleLam]; rw [ite_eq_left hs.le]
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp [triangleLam]
  rw [ite_eq_left hx1.le]
  have hcoef : (a / (b - a)) * (a - b) = -a := by field_simp [hba_ne]; ring
  rw [hcoef]; ring

/-- Coupled first-order ODE `(f2)` (`6v_perm4.tex:1322`):
`λ'(x) / λ(x)² = -(a / b) μ((1 - a x) / b)` for `0 < x < 1 / a`. -/
theorem triangleLam_ode_f2 {a b x : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 / a)) :
    deriv (triangleLam a b) x / (triangleLam a b x) ^ 2 =
      -(a / b) * triangleMu a b ((1 - a * x) / b) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hpos : 0 < triangleLin a b x := triangleLin_pos ha hb ⟨hx.1.le, hx.2.le⟩
  have hlam_pos : 0 < triangleLam a b x := triangleLam_pos ha hb hx.1.le
  have hax_lt : a * x < 1 := by
    have h := mul_lt_mul_of_pos_left hx.2 ha0; rwa [mul_one_div_cancel ha0.ne'] at h
  have hy_le : (1 - a * x) / b ≤ 1 / b :=
    div_le_div_of_nonneg_right (by nlinarith [hx.1, ha0]) hb0.le
  have hlin_y : triangleLin b a ((1 - a * x) / b) = (a / b) * triangleLin a b x := by
    dsimp [triangleLin]; field_simp [hb0.ne']; ring
  have hprod : (a / b) * triangleMu a b ((1 - a * x) / b) * triangleLam a b x =
      a / triangleLin a b x := by
    dsimp [triangleMu, triangleLam]
    rw [ite_eq_left hy_le, ite_eq_left hx.2.le, hlin_y]
    have hpos_y : 0 < (a / b) * triangleLin a b x := mul_pos (div_pos ha0 hb0) hpos
    refine eq_of_pos_of_log_eq
      (mul_pos (mul_pos (div_pos ha0 hb0)
        (mul_pos (Real.rpow_pos_of_pos ha0 _) (Real.rpow_pos_of_pos hpos_y _)))
        (mul_pos (Real.rpow_pos_of_pos hb0 _) (Real.rpow_pos_of_pos hpos _)))
      (div_pos ha0 hpos) ?_
    rw [Real.log_mul (mul_pos (div_pos ha0 hb0)
          (mul_pos (Real.rpow_pos_of_pos ha0 _) (Real.rpow_pos_of_pos hpos_y _))).ne'
          (mul_pos (Real.rpow_pos_of_pos hb0 _) (Real.rpow_pos_of_pos hpos _)).ne',
      Real.log_mul (div_pos ha0 hb0).ne'
        (mul_pos (Real.rpow_pos_of_pos ha0 _) (Real.rpow_pos_of_pos hpos_y _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos ha0 _).ne' (Real.rpow_pos_of_pos hpos_y _).ne',
      Real.log_mul (Real.rpow_pos_of_pos hb0 _).ne' (Real.rpow_pos_of_pos hpos _).ne',
      Real.log_div ha0.ne' hb0.ne', Real.log_rpow ha0, Real.log_rpow hpos_y,
      Real.log_mul (div_pos ha0 hb0).ne' hpos.ne', Real.log_div ha0.ne' hb0.ne',
      Real.log_rpow hb0, Real.log_rpow hpos, Real.log_div ha0.ne' hpos.ne']
    field_simp [hab_ne, hba_ne]; ring
  rw [(hasDerivAt_triangleLam ha hb hab hx.1.le hx.2).deriv]
  have h1 : triangleLam a b x * (-a / triangleLin a b x) / (triangleLam a b x) ^ 2 =
      -(a / triangleLin a b x) / triangleLam a b x := by
    field_simp [hlam_pos.ne']
  rw [h1, ← hprod]
  field_simp [hlam_pos.ne']

/-- Coupled first-order ODE `(g2)` (`6v_perm4.tex:1324`):
`μ'(y) / μ(y)² = -(b / a) λ((1 - b y) / a)` for `0 < y < 1 / b`. -/
theorem triangleMu_ode_g2 {a b y : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    (hy : y ∈ Set.Ioo (0 : ℝ) (1 / b)) :
    deriv (triangleMu a b) y / (triangleMu a b y) ^ 2 =
      -(b / a) * triangleLam a b ((1 - b * y) / a) :=
  triangleLam_ode_f2 hb ha hab.symm hy

/-- Decoupled ODE `6v_perm4.tex:1326`:
`(λ'(x) / λ(x)²)' = -(b / a) λ'(x)² / λ(x)³` for `0 < x < 1 / a`. -/
theorem triangleLam_second_ode {a b x : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 / a)) :
    deriv (fun s ↦ deriv (triangleLam a b) s / (triangleLam a b s) ^ 2) x =
      -(b / a) * (deriv (triangleLam a b) x) ^ 2 / (triangleLam a b x) ^ 3 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlam_pos : 0 < triangleLam a b x := triangleLam_pos ha hb hx.1.le
  have hax_lt : a * x < 1 := by
    have h := mul_lt_mul_of_pos_left hx.2 ha0; rwa [mul_one_div_cancel ha0.ne'] at h
  let y := (1 - a * x) / b
  have hy : y ∈ Set.Ioo (0 : ℝ) (1 / b) :=
    ⟨div_pos (by linarith) hb0, div_lt_div_of_pos_right (by nlinarith [hx.1]) hb0⟩
  have hmu_pos : 0 < triangleMu a b y := triangleLam_pos hb ha hy.1.le
  have heq_ev : (fun s ↦ deriv (triangleLam a b) s / (triangleLam a b s) ^ 2) =ᶠ[𝓝 x]
      fun s ↦ -(a / b) * triangleMu a b ((1 - a * s) / b) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
    exact triangleLam_ode_f2 ha hb hab hs
  have hd_aff : HasDerivAt (fun s : ℝ ↦ (1 - a * s) / b) (-a / b) x :=
    ((((hasDerivAt_id x).const_mul a).const_sub 1).div_const b).congr_deriv (by ring)
  have hd_mu : HasDerivAt (triangleMu a b)
      (triangleMu a b y * (-b / triangleLin b a y)) y :=
    hasDerivAt_triangleLam hb ha hab.symm hy.1.le hy.2
  have hd_comp := ((hd_mu.comp x hd_aff).const_mul (-(a / b)))
  have hderiv_mu : deriv (triangleMu a b) y = triangleMu a b y * (-b / triangleLin b a y) :=
    hd_mu.deriv
  rw [Filter.EventuallyEq.deriv_eq heq_ev]
  have hd_eq : deriv (fun s ↦ -(a / b) * triangleMu a b ((1 - a * s) / b)) x =
      -(a / b) * (deriv (triangleMu a b) y * (-a / b)) := by
    rw [hderiv_mu]; exact hd_comp.deriv
  rw [hd_eq]
  have hg2 := triangleMu_ode_g2 ha hb hab hy
  have hinv_x : (1 - b * y) / a = x := by dsimp [y]; field_simp [ha0.ne', hb0.ne']; ring
  rw [hinv_x] at hg2
  have hf2 := triangleLam_ode_f2 ha hb hab hx
  have hmu_val : triangleMu a b y =
      -(b / a) * (deriv (triangleLam a b) x / (triangleLam a b x) ^ 2) := by
    have := congrArg (fun z ↦ -(b / a) * z) hf2
    dsimp [y] at this ⊢
    field_simp [ha0.ne', hb0.ne'] at this ⊢
    linarith
  have hd_mu_val : deriv (triangleMu a b) y =
      -(b / a) * triangleLam a b x * (triangleMu a b y) ^ 2 := by
    have := (div_eq_iff (pow_ne_zero 2 hmu_pos.ne')).mp hg2
    linarith
  rw [hd_mu_val, hmu_val]
  field_simp [ha0.ne', hb0.ne', hlam_pos.ne']

/-- Logarithmic representation `λ(x) = e^{F(x)}` and ODE `F''(x) = (1 - b / a) F'(x)²`
(`6v_perm4.tex:1327-1330`). -/
theorem triangleLogLam_ode_and_formula {a b x : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 / a)) :
    Real.exp (triangleLogLam a b x) = triangleLam a b x ∧
    triangleLogLam a b x =
      (a / (a - b)) * Real.log b - (a / (a - b)) * Real.log ((a - b) * x + b - 1) ∧
    deriv (deriv (triangleLogLam a b)) x = (1 - b / a) * (deriv (triangleLogLam a b) x) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hlam_pos : 0 < triangleLam a b x := triangleLam_pos ha hb hx.1.le
  have hexp : Real.exp (triangleLogLam a b x) = triangleLam a b x :=
    Real.exp_log hlam_pos
  have hform_pt : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / a),
      triangleLogLam a b s =
        (a / (a - b)) * Real.log b - (a / (a - b)) * Real.log ((a - b) * s + b - 1) := by
    intro s hs
    have hlin_s : 0 < triangleLin a b s := triangleLin_pos ha hb ⟨hs.1.le, hs.2.le⟩
    dsimp [triangleLogLam, triangleLam]
    rw [ite_eq_left hs.2.le,
      Real.log_mul (Real.rpow_pos_of_pos hb0 _).ne' (Real.rpow_pos_of_pos hlin_s _).ne',
      Real.log_rpow hb0, Real.log_rpow hlin_s]
    dsimp [triangleLin]
    field_simp [hab_ne, hba_ne]; ring
  have hd1_pt : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / a),
      deriv (triangleLogLam a b) s = -a / triangleLin a b s := by
    intro s hs
    have hlin_s : 0 < triangleLin a b s := triangleLin_pos ha hb ⟨hs.1.le, hs.2.le⟩
    have hd_lam := hasDerivAt_triangleLam ha hb hab hs.1.le hs.2
    have hlam_s : 0 < triangleLam a b s := triangleLam_pos ha hb hs.1.le
    have hd_log := hd_lam.log hlam_s.ne'
    have hfn : (fun t ↦ Real.log (triangleLam a b t)) = triangleLogLam a b := rfl
    rw [hfn] at hd_log
    rw [hd_log.deriv]
    field_simp [hlam_s.ne']
  have heq_d1 : deriv (triangleLogLam a b) =ᶠ[𝓝 x] fun s ↦ -a / triangleLin a b s := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
    exact hd1_pt s hs
  have hpos_x : 0 < triangleLin a b x := triangleLin_pos ha hb ⟨hx.1.le, hx.2.le⟩
  have hd_lin : HasDerivAt (triangleLin a b) (a - b) x := by
    rw [triangleLin_eq]
    exact ((((hasDerivAt_id x).const_mul (a - b)).add_const b).sub_const 1).congr_deriv
      (by ring)
  have hd2 : HasDerivAt (fun s ↦ -a / triangleLin a b s)
      (a * (a - b) / (triangleLin a b x) ^ 2) x :=
    ((hasDerivAt_const x (-a)).div hd_lin hpos_x.ne').congr_deriv (by ring)
  refine ⟨hexp, hform_pt x hx, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq heq_d1, hd2.deriv, hd1_pt x hx]
  field_simp [ha0.ne', hpos_x.ne']

/-! ### 3. Integral System `(la)`–`(mu2)` and Marginals (`6v_perm4.tex:1305, 1315-1318`) -/

private lemma neg_trianglePrim_at_inv {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) :
    -trianglePrim b a (1 / b) = triangleConst b a * (1 - 1 / b) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hlin : triangleLin b a (1 / b) = a * (b - 1) / b := by
    dsimp [triangleLin]; field_simp [hb0.ne']; ring
  have hlin_pos : 0 < a * (b - 1) / b := div_pos (mul_pos ha0 hb1) hb0
  have h1b : 1 - 1 / b = (b - 1) / b := by field_simp [hb0.ne']
  dsimp [trianglePrim]
  rw [hlin, h1b]
  have hlhs_eq : -(-(1 / a) * a ^ (b / (b - a)) * (a * (b - 1) / b) ^ (a / (a - b))) =
      (1 / a) * a ^ (b / (b - a)) * (a * (b - 1) / b) ^ (a / (a - b)) := by ring
  rw [hlhs_eq]
  refine eq_of_pos_of_log_eq
    (mul_pos (mul_pos (one_div_pos.mpr ha0) (Real.rpow_pos_of_pos ha0 _))
      (Real.rpow_pos_of_pos hlin_pos _))
    (mul_pos (triangleConst_pos hb a) (div_pos hb1 hb0)) ?_
  rw [Real.log_mul (mul_pos (one_div_pos.mpr ha0) (Real.rpow_pos_of_pos ha0 _)).ne'
        (Real.rpow_pos_of_pos hlin_pos _).ne',
    Real.log_mul (one_div_pos.mpr ha0).ne' (Real.rpow_pos_of_pos ha0 _).ne',
    Real.log_div one_ne_zero ha0.ne', Real.log_one, zero_sub,
    Real.log_rpow ha0, Real.log_rpow hlin_pos,
    Real.log_div (mul_pos ha0 hb1).ne' hb0.ne', Real.log_mul ha0.ne' hb1.ne',
    Real.log_mul (triangleConst_pos hb a).ne' (div_pos hb1 hb0).ne']
  dsimp [triangleConst]
  rw [Real.log_rpow (div_pos hb0 hb1), Real.log_div hb0.ne' hb1.ne',
    Real.log_div hb1.ne' hb0.ne']
  field_simp [hab_ne, hba_ne]; ring

private lemma neg_trianglePrim_at_zero {a b : ℝ} (ha : 1 < a) (hab : a ≠ b) :
    -trianglePrim b a 0 = 1 / triangleConst a b := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hlin : triangleLin b a 0 = a - 1 := by dsimp [triangleLin]; ring
  dsimp [trianglePrim]
  rw [hlin]
  have hlhs_eq : -(-(1 / a) * a ^ (b / (b - a)) * (a - 1) ^ (a / (a - b))) =
      (1 / a) * a ^ (b / (b - a)) * (a - 1) ^ (a / (a - b)) := by ring
  rw [hlhs_eq]
  refine eq_of_pos_of_log_eq
    (mul_pos (mul_pos (one_div_pos.mpr ha0) (Real.rpow_pos_of_pos ha0 _))
      (Real.rpow_pos_of_pos ha1 _))
    (one_div_pos.mpr (triangleConst_pos ha b)) ?_
  rw [Real.log_mul (mul_pos (one_div_pos.mpr ha0) (Real.rpow_pos_of_pos ha0 _)).ne'
        (Real.rpow_pos_of_pos ha1 _).ne',
    Real.log_mul (one_div_pos.mpr ha0).ne' (Real.rpow_pos_of_pos ha0 _).ne',
    Real.log_div one_ne_zero ha0.ne', Real.log_div one_ne_zero (triangleConst_pos ha b).ne',
    Real.log_one, zero_sub, zero_sub, Real.log_rpow ha0, Real.log_rpow ha1]
  dsimp [triangleConst]
  rw [Real.log_rpow (div_pos ha0 ha1), Real.log_div ha0.ne' ha1.ne']
  field_simp [hab_ne, hba_ne]; ring

private lemma neg_trianglePrim_at_cut {a b x : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / a)) :
    -trianglePrim b a ((1 - a * x) / b) = 1 / triangleLam a b x := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hpos : 0 < triangleLin a b x := triangleLin_pos ha hb hx
  have hlin : triangleLin b a ((1 - a * x) / b) = (a / b) * triangleLin a b x := by
    dsimp [triangleLin]; field_simp [hb0.ne']; ring
  have hlin_pos : 0 < (a / b) * triangleLin a b x := mul_pos (div_pos ha0 hb0) hpos
  dsimp [trianglePrim, triangleLam]
  rw [hlin, ite_eq_left hx.2]
  have hlhs_eq : -(-(1 / a) * a ^ (b / (b - a)) *
        ((a / b) * triangleLin a b x) ^ (a / (a - b))) =
      (1 / a) * a ^ (b / (b - a)) * ((a / b) * triangleLin a b x) ^ (a / (a - b)) := by ring
  rw [hlhs_eq]
  refine eq_of_pos_of_log_eq
    (mul_pos (mul_pos (one_div_pos.mpr ha0) (Real.rpow_pos_of_pos ha0 _))
      (Real.rpow_pos_of_pos hlin_pos _))
    (one_div_pos.mpr (mul_pos (Real.rpow_pos_of_pos hb0 _) (Real.rpow_pos_of_pos hpos _))) ?_
  rw [Real.log_mul (mul_pos (one_div_pos.mpr ha0) (Real.rpow_pos_of_pos ha0 _)).ne'
        (Real.rpow_pos_of_pos hlin_pos _).ne',
    Real.log_mul (one_div_pos.mpr ha0).ne' (Real.rpow_pos_of_pos ha0 _).ne',
    Real.log_div one_ne_zero ha0.ne',
    Real.log_div one_ne_zero
      (mul_pos (Real.rpow_pos_of_pos hb0 _) (Real.rpow_pos_of_pos hpos _)).ne',
    Real.log_one, zero_sub, zero_sub, Real.log_rpow ha0, Real.log_rpow hlin_pos,
    Real.log_mul (div_pos ha0 hb0).ne' hpos.ne', Real.log_div ha0.ne' hb0.ne',
    Real.log_mul (Real.rpow_pos_of_pos hb0 _).ne' (Real.rpow_pos_of_pos hpos _).ne',
    Real.log_rpow hb0, Real.log_rpow hpos]
  field_simp [hab_ne, hba_ne]; ring

/-- Coupled integral system `(la)`, `(mu)`, `(la2)`, `(mu2)` (`6v_perm4.tex:1315-1318`). -/
theorem triangle_integral_equations {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) :
    (∀ x ∈ Set.Icc (0 : ℝ) (1 / a),
      triangleLam a b x * triangleConst b a * (1 - 1 / b) +
        triangleLam a b x * ∫ y in ((1 - a * x) / b)..(1 / b), triangleMu a b y = 1) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) (1 / b),
      triangleMu a b y * triangleConst a b * (1 - 1 / a) +
        triangleMu a b y * ∫ x in ((1 - b * y) / a)..(1 / a), triangleLam a b x = 1) ∧
    (triangleConst a b * (∫ y in (0 : ℝ)..(1 / b), triangleMu a b y) +
      triangleConst a b * triangleConst b a * (1 - 1 / b) = 1) ∧
    (triangleConst b a * (∫ x in (0 : ℝ)..(1 / a), triangleLam a b x) +
      triangleConst a b * triangleConst b a * (1 - 1 / a) = 1) := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have h1b_le : 1 / b ≤ 1 := div_le_one_of_le₀ (by linarith) hb0.le
  have h1a_le : 1 / a ≤ 1 := div_le_one_of_le₀ (by linarith) ha0.le
  have hmu_cont : ContinuousOn (triangleMu a b) (Set.Icc 0 1) :=
    continuousOn_triangleLam hb ha hab.symm
  have hlam_cont : ContinuousOn (triangleLam a b) (Set.Icc 0 1) :=
    continuousOn_triangleLam ha hb hab
  have hla : ∀ {a' b' : ℝ}, 1 < a' → 1 < b' → a' ≠ b' →
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / a'),
        triangleLam a' b' x * triangleConst b' a' * (1 - 1 / b') +
          triangleLam a' b' x * ∫ y in ((1 - a' * x) / b')..(1 / b'), triangleLam b' a' y = 1) ∧
      (triangleConst a' b' * (∫ y in (0 : ℝ)..(1 / b'), triangleLam b' a' y) +
        triangleConst a' b' * triangleConst b' a' * (1 - 1 / b') = 1) := by
    intro a' b' ha' hb' hab'
    have ha'0 : 0 < a' := by linarith
    have hb'0 : 0 < b' := by linarith
    have h1b'_le : 1 / b' ≤ 1 := div_le_one_of_le₀ (by linarith) hb'0.le
    have hcont' := continuousOn_triangleLam hb' ha' hab'.symm
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hax_le : a' * x ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hx.2 ha'0.le
        rwa [mul_one_div_cancel ha'0.ne'] at h
      have hy0_nn : 0 ≤ (1 - a' * x) / b' := div_nonneg (by linarith) hb'0.le
      have hy0_le : (1 - a' * x) / b' ≤ 1 / b' :=
        div_le_div_of_nonneg_right (by nlinarith [hx.1]) hb'0.le
      have hsub_01 : Set.uIcc ((1 - a' * x) / b') (1 / b') ⊆ Set.Icc 0 1 := by
        rw [Set.uIcc_of_le hy0_le]; exact Set.Icc_subset_Icc hy0_nn h1b'_le
      have hsub_1b : Set.uIcc ((1 - a' * x) / b') (1 / b') ⊆ Set.Icc 0 (1 / b') := by
        rw [Set.uIcc_of_le hy0_le]; exact Set.Icc_subset_Icc hy0_nn le_rfl
      have hint_val : ∫ y in ((1 - a' * x) / b')..(1 / b'), triangleLam b' a' y =
          trianglePrim b' a' (1 / b') - trianglePrim b' a' ((1 - a' * x) / b') :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y hy ↦ hasDerivAt_trianglePrim hb' ha' hab'.symm (hsub_1b hy))
          (hcont'.mono hsub_01).intervalIntegrable
      have hlam_pos : 0 < triangleLam a' b' x := triangleLam_pos ha' hb' hx.1
      have hp1 := neg_trianglePrim_at_inv ha' hb' hab'
      have hp2 := neg_trianglePrim_at_cut ha' hb' hab' hx
      rw [hint_val]
      have hdiff : trianglePrim b' a' (1 / b') - trianglePrim b' a' ((1 - a' * x) / b') =
          1 / triangleLam a' b' x - triangleConst b' a' * (1 - 1 / b') := by linarith
      rw [hdiff]
      field_simp [hlam_pos.ne']; ring
    · have h0_le : (0 : ℝ) ≤ 1 / b' := by positivity
      have hsub_01 : Set.uIcc (0 : ℝ) (1 / b') ⊆ Set.Icc 0 1 := by
        rw [Set.uIcc_of_le h0_le]; exact Set.Icc_subset_Icc le_rfl h1b'_le
      have hsub_1b : Set.uIcc (0 : ℝ) (1 / b') ⊆ Set.Icc 0 (1 / b') := by
        rw [Set.uIcc_of_le h0_le]
      have hint_val : ∫ y in (0 : ℝ)..(1 / b'), triangleLam b' a' y =
          trianglePrim b' a' (1 / b') - trianglePrim b' a' 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y hy ↦ hasDerivAt_trianglePrim hb' ha' hab'.symm (hsub_1b hy))
          (hcont'.mono hsub_01).intervalIntegrable
      have hc_pos : 0 < triangleConst a' b' := triangleConst_pos ha' b'
      have hp1 := neg_trianglePrim_at_inv ha' hb' hab'
      have hp0 := neg_trianglePrim_at_zero ha' hab'
      rw [hint_val]
      have hdiff : trianglePrim b' a' (1 / b') - trianglePrim b' a' 0 =
          1 / triangleConst a' b' - triangleConst b' a' * (1 - 1 / b') := by linarith
      rw [hdiff]
      field_simp [hc_pos.ne']; ring
  obtain ⟨h1, h3⟩ := hla ha hb hab
  obtain ⟨h2, h4⟩ := hla hb ha hab.symm
  refine ⟨h1, h2, h3, ?_⟩
  linarith [h4]

/-- Uniform horizontal and vertical marginals of `triangleDensity a b` on `[0, 1]`
(`6v_perm4.tex:1305`). -/
theorem triangleDensity_uniform_marginals {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..1, triangleDensity a b (x, y) = 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ y in (0 : ℝ)..1, triangleDensity a b (x, y) = 1) := by
  have hcol_gen : ∀ {a' b' : ℝ}, 1 < a' → 1 < b' → a' ≠ b' →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ y in (0 : ℝ)..1, triangleDensity a' b' (x, y) = 1 := by
    intro a' b' ha' hb' hab' x hx
    have ha'0 : 0 < a' := by linarith
    have hb'0 : 0 < b' := by linarith
    have h1b_nn : (0 : ℝ) ≤ 1 / b' := by positivity
    have h1b_le : 1 / b' ≤ 1 := div_le_one_of_le₀ (by linarith) hb'0.le
    have hmu_cont : ContinuousOn (triangleMu a' b') (Set.Icc 0 1) :=
      continuousOn_triangleLam hb' ha' hab'.symm
    obtain ⟨hla1, _, hla2, _⟩ := triangle_integral_equations ha' hb' hab'
    by_cases hx_le : x ≤ 1 / a'
    · let y₀ := (1 - a' * x) / b'
      have hax_le : a' * x ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hx_le ha'0.le
        rwa [mul_one_div_cancel ha'0.ne'] at h
      have hy₀_nn : 0 ≤ y₀ := div_nonneg (by linarith) hb'0.le
      have hy₀_1b : y₀ ≤ 1 / b' := div_le_div_of_nonneg_right (by nlinarith [hx.1]) hb'0.le
      -- Piece `[0, y₀]` vanishes a.e.
      have hpiece1_ae :
          (fun y ↦ triangleDensity a' b' (x, y)) =ᵐ[volume.restrict (Set.uIoc 0 y₀)]
          fun _ ↦ (0 : ℝ) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hy₀_nn]
        have hfin : ({y₀} : Set ℝ)ᶜ ∈ ae volume :=
          compl_mem_ae_iff.mpr (Real.volume_singleton)
        filter_upwards [hfin] with y hy_ne hy_mem
        have hy_lt : y < y₀ := lt_of_le_of_ne hy_mem.2 hy_ne
        have hlt1 : a' * x + b' * y < 1 := by
          have hby : y * b' < 1 - a' * x := (lt_div_iff₀ hb'0).mp hy_lt
          linarith
        exact (triangleDensity_five_branches ha' hb' hx
          ⟨hy_mem.1.le, hy_mem.2.trans (hy₀_1b.trans h1b_le)⟩).2.2.2.2 hlt1
      have hint1 : IntervalIntegrable (fun y ↦ triangleDensity a' b' (x, y)) volume 0 y₀ :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hpiece1_ae.symm
      have hval1 : ∫ y in (0 : ℝ)..y₀, triangleDensity a' b' (x, y) = 0 := by
        rw [intervalIntegral.integral_congr_ae_restrict hpiece1_ae, intervalIntegral.integral_zero]
      -- Piece `[y₀, 1 / b']` equals `λ(x) * μ(y)`.
      have hpiece2_eq : Set.EqOn (fun y ↦ triangleDensity a' b' (x, y))
          (fun y ↦ triangleLam a' b' x * triangleMu a' b' y) (Set.uIcc y₀ (1 / b')) := by
        intro y hy; dsimp only
        rw [Set.uIcc_of_le hy₀_1b] at hy
        have hy_01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy₀_nn.trans hy.1, hy.2.trans h1b_le⟩
        have hge1 : 1 ≤ a' * x + b' * y := by
          have hby : 1 - a' * x ≤ y * b' := (div_le_iff₀ hb'0).mp hy.1
          linarith
        rw [triangleDensity_eq_factorization ha' hb' hab',
          Set.indicator_of_mem
            (show (x, y) ∈ triangleActiveSet a' b' from ⟨⟨hx, hy_01⟩, hge1⟩)]
      have hsub2 : Set.uIcc y₀ (1 / b') ⊆ Set.Icc 0 1 := by
        rw [Set.uIcc_of_le hy₀_1b]; exact Set.Icc_subset_Icc hy₀_nn h1b_le
      have hint2_rhs : IntervalIntegrable (fun y ↦ triangleLam a' b' x * triangleMu a' b' y)
          volume y₀ (1 / b') :=
        ((continuousOn_const.mul hmu_cont).mono hsub2).intervalIntegrable
      have hint2 :
          IntervalIntegrable (fun y ↦ triangleDensity a' b' (x, y)) volume y₀ (1 / b') :=
        hint2_rhs.congr fun y hy ↦ (hpiece2_eq (Set.uIoc_subset_uIcc hy)).symm
      have hval2 : ∫ y in y₀..(1 / b'), triangleDensity a' b' (x, y) =
          triangleLam a' b' x * ∫ y in y₀..(1 / b'), triangleMu a' b' y := by
        rw [intervalIntegral.integral_congr hpiece2_eq, intervalIntegral.integral_const_mul]
      -- Piece `[1 / b', 1]` equals `λ(x) * c₂` across `[1 / b', 1]`.
      have hpiece3_eq : Set.EqOn (fun y ↦ triangleDensity a' b' (x, y))
          (fun _ ↦ triangleLam a' b' x * triangleConst b' a') (Set.uIcc (1 / b') 1) := by
        intro y hy; dsimp only
        rw [Set.uIcc_of_le h1b_le] at hy
        have hy_01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨h1b_nn.trans hy.1, hy.2⟩
        have hby : 1 ≤ b' * y := by
          have h := mul_le_mul_of_nonneg_left hy.1 hb'0.le
          rwa [mul_one_div_cancel hb'0.ne'] at h
        have hge1 : 1 ≤ a' * x + b' * y := by nlinarith [hx.1]
        rw [triangleDensity_eq_factorization ha' hb' hab',
          Set.indicator_of_mem
            (show (x, y) ∈ triangleActiveSet a' b' from ⟨⟨hx, hy_01⟩, hge1⟩)]
        dsimp [triangleMu, triangleLam]
        by_cases hle_y : y ≤ 1 / b'
        · have hy_eq : y = 1 / b' := le_antisymm hle_y hy.1
          rw [ite_eq_left hle_y, hy_eq, triangleLam_breakpoint hb' ha' hab'.symm]
        · rw [ite_eq_right hle_y]
      have hint3 : IntervalIntegrable (fun y ↦ triangleDensity a' b' (x, y)) volume (1 / b') 1 :=
        (intervalIntegrable_const (c := triangleLam a' b' x * triangleConst b' a')).congr
          fun y hy ↦ (hpiece3_eq (Set.uIoc_subset_uIcc hy)).symm
      have hval3 : ∫ y in (1 / b')..1, triangleDensity a' b' (x, y) =
          triangleLam a' b' x * triangleConst b' a' * (1 - 1 / b') := by
        rw [intervalIntegral.integral_congr hpiece3_eq, intervalIntegral.integral_const,
          smul_eq_mul]
        ring
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
        (hint1.trans hint2) hint3).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      rw [hsplit1, hsplit2, hval1, hval2, hval3, zero_add]
      linarith [hla1 x ⟨hx.1, hx_le⟩]
    · have hx_gt : 1 / a' < x := not_le.mp hx_le
      have hax_gt : 1 < a' * x := by
        have h := mul_lt_mul_of_pos_left hx_gt ha'0; rwa [mul_one_div_cancel ha'0.ne'] at h
      have hpiece_all : Set.EqOn (fun y ↦ triangleDensity a' b' (x, y))
          (fun y ↦ triangleConst a' b' * triangleMu a' b' y) (Set.uIcc 0 1) := by
        intro y hy; dsimp only
        rw [Set.uIcc_of_le zero_le_one] at hy
        have hge1 : 1 ≤ a' * x + b' * y := by nlinarith [hy.1]
        rw [triangleDensity_eq_factorization ha' hb' hab',
          Set.indicator_of_mem
            (show (x, y) ∈ triangleActiveSet a' b' from ⟨⟨hx, hy⟩, hge1⟩)]
        dsimp [triangleLam]
        rw [ite_eq_right hx_le]
      have hint_mu1 : IntervalIntegrable (triangleMu a' b') volume 0 (1 / b') :=
        (hmu_cont.mono (by
          rw [Set.uIcc_of_le h1b_nn]; exact Set.Icc_subset_Icc le_rfl h1b_le)).intervalIntegrable
      have hmu_const : Set.EqOn (triangleMu a' b') (fun _ ↦ triangleConst b' a')
          (Set.uIcc (1 / b') 1) := by
        intro y hy; dsimp only
        rw [Set.uIcc_of_le h1b_le] at hy
        dsimp [triangleMu, triangleLam]
        by_cases hle_y : y ≤ 1 / b'
        · rw [ite_eq_left hle_y, le_antisymm hle_y hy.1, triangleLam_breakpoint hb' ha' hab'.symm]
        · rw [ite_eq_right hle_y]
      have hint_mu2 : IntervalIntegrable (triangleMu a' b') volume (1 / b') 1 :=
        (intervalIntegrable_const (c := triangleConst b' a')).congr
          fun y hy ↦ (hmu_const (Set.uIoc_subset_uIcc hy)).symm
      rw [intervalIntegral.integral_congr hpiece_all, intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add_adjacent_intervals hint_mu1 hint_mu2,
        intervalIntegral.integral_congr hmu_const, intervalIntegral.integral_const, smul_eq_mul]
      linarith [hla2]
  refine ⟨fun y hy ↦ ?_, hcol_gen ha hb hab⟩
  have hswap : (fun x ↦ triangleDensity a b (x, y)) = fun x ↦ triangleDensity b a (y, x) :=
    funext fun x ↦ triangleDensity_swap ha hb hab x y
  rw [hswap]
  exact hcol_gen hb ha hab.symm y hy

/-! ### 4. Permuton, Height Function, and Unique Maximization at `r = 0` (`eq_x52`) -/

lemma exists_pos_bounds_triangleLam {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c ≤ triangleLam a b x ∧ triangleLam a b x ≤ C := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  let m := min (b - 1) (b * (a - 1) / a)
  let M := max (b - 1) (b * (a - 1) / a)
  have hm_pos : 0 < m := lt_min (by linarith) (div_pos (mul_pos hb0 (by linarith)) ha0)
  have hmM : m ≤ M := (min_le_left (b - 1) (b * (a - 1) / a)).trans (le_max_left _ _)
  let p := a / (b - a)
  let rlo := b ^ (a / (a - b)) * Real.exp (min (Real.log m * p) (Real.log M * p))
  let rhi := b ^ (a / (a - b)) * Real.exp (max (Real.log m * p) (Real.log M * p))
  let c := min rlo (triangleConst a b)
  let C := max rhi (triangleConst a b)
  have hrlo_pos : 0 < rlo := mul_pos (Real.rpow_pos_of_pos hb0 _) (Real.exp_pos _)
  have hc_pos : 0 < c := lt_min hrlo_pos (triangleConst_pos ha b)
  refine ⟨c, C, hc_pos, (min_le_right _ _).trans (le_max_right _ _), fun x hx ↦ ?_⟩
  dsimp [triangleLam]
  split_ifs with hx_le
  · have hax_le : a * x ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hx_le ha0.le
      rwa [mul_one_div_cancel ha0.ne'] at h
    have hax_nn : 0 ≤ a * x := mul_nonneg ha0.le hx.1
    have hconv : triangleLin a b x =
        (1 - a * x) * (b - 1) + (a * x) * (b * (a - 1) / a) := by
      dsimp [triangleLin]; field_simp [ha0.ne']; ring
    have hlin_lo : m ≤ triangleLin a b x := by
      rw [hconv]
      calc m = (1 - a * x) * m + (a * x) * m := by ring
        _ ≤ (1 - a * x) * (b - 1) + (a * x) * (b * (a - 1) / a) :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hax_nn)
    have hlin_hi : triangleLin a b x ≤ M := by
      rw [hconv]
      calc (1 - a * x) * (b - 1) + (a * x) * (b * (a - 1) / a)
          ≤ (1 - a * x) * M + (a * x) * M :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hax_nn)
        _ = M := by ring
    have hlin_pos : 0 < triangleLin a b x := hm_pos.trans_le hlin_lo
    have hlog_lo := Real.log_le_log hm_pos hlin_lo
    have hlog_hi := Real.log_le_log hlin_pos hlin_hi
    have hp_bnd : min (Real.log m * p) (Real.log M * p) ≤ Real.log (triangleLin a b x) * p ∧
        Real.log (triangleLin a b x) * p ≤ max (Real.log m * p) (Real.log M * p) := by
      rcases le_total 0 p with hp0 | hp0
      · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hlog_lo hp0),
          (mul_le_mul_of_nonneg_right hlog_hi hp0).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hlog_hi hp0),
          (mul_le_mul_of_nonpos_right hlog_lo hp0).trans (le_max_left _ _)⟩
    rw [Real.rpow_def_of_pos hlin_pos p]
    have hb_rpow := (Real.rpow_pos_of_pos hb0 (a / (a - b))).le
    exact ⟨(min_le_left _ _).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp_bnd.1) hb_rpow),
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp_bnd.2) hb_rpow).trans (le_max_left _ _)⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩

lemma measurable_triangleLam_ind {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    Measurable (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then triangleLam a b x else 0) := by
  have ha0 : 0 < a := by linarith
  have h1a_le : 1 / a ≤ 1 := div_le_one_of_le₀ (by linarith) ha0.le
  have heq : (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then triangleLam a b x else 0) =
      fun x : ℝ ↦
        if x ∈ Set.Icc (0 : ℝ) (1 / a) then
          b ^ (a / (a - b)) * Real.exp (Real.log (triangleLin a b x) * (a / (b - a)))
        else if x ∈ Set.Ioc (1 / a) 1 then triangleConst a b
        else 0 := by
    ext x
    by_cases hx1 : x ∈ Set.Icc (0 : ℝ) (1 / a)
    · have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx1.1, hx1.2.trans h1a_le⟩
      have hpos : 0 < triangleLin a b x := triangleLin_pos ha hb hx1
      rw [ite_eq_left hx01, ite_eq_left hx1]
      dsimp [triangleLam]
      rw [ite_eq_left hx1.2, Real.rpow_def_of_pos hpos]
    · rw [ite_eq_right hx1]
      by_cases hx2 : x ∈ Set.Ioc (1 / a) 1
      · have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(by positivity : (0 : ℝ) ≤ 1 / a).trans hx2.1.le,
          hx2.2⟩
        rw [ite_eq_left hx01, ite_eq_left hx2]
        dsimp [triangleLam]
        rw [ite_eq_right (not_le.mpr hx2.1)]
      · have hnot01 : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ by
          by_cases hle : x ≤ 1 / a
          · exact hx1 ⟨h.1, hle⟩
          · exact hx2 ⟨not_le.mp hle, h.2⟩
        rw [ite_eq_right hnot01, ite_eq_right hx2]
  rw [heq]
  have hm_lin : Measurable (triangleLin a b) := by rw [triangleLin_eq]; fun_prop
  have hm_branch1 : Measurable (fun x : ℝ ↦
      b ^ (a / (a - b)) * Real.exp (Real.log (triangleLin a b x) * (a / (b - a)))) :=
    measurable_const.mul (Real.continuous_exp.measurable.comp
      ((Real.measurable_log.comp hm_lin).mul measurable_const))
  exact Measurable.ite measurableSet_Icc hm_branch1
    (Measurable.ite measurableSet_Ioc measurable_const measurable_const)

lemma measurable_triangleDensity {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) :
    Measurable (triangleDensity a b) := by
  classical
  have heq : triangleDensity a b = fun p : ℝ × ℝ ↦
      if p ∈ triangleActiveSet a b then
        (if p.1 ∈ Set.Icc (0 : ℝ) 1 then triangleLam a b p.1 else 0) *
          (if p.2 ∈ Set.Icc (0 : ℝ) 1 then triangleLam b a p.2 else 0)
      else 0 := by
    ext p
    rw [triangleDensity_eq_factorization ha hb hab p]
    by_cases hp : p ∈ triangleActiveSet a b
    · rw [Set.indicator_of_mem hp, ite_eq_left hp, ite_eq_left hp.1.1, ite_eq_left hp.1.2,
        triangleMu_def]
    · rw [Set.indicator_of_notMem hp, ite_eq_right hp]
  rw [heq]
  exact Measurable.ite (measurableSet_triangleActiveSet a b)
    (((measurable_triangleLam_ind ha hb).comp measurable_fst).mul
      ((measurable_triangleLam_ind hb ha).comp measurable_snd))
    measurable_const


end Papers.arxiv_2408_14446

end
