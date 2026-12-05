module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, Stéphane Mussard, Paola
   Ravelojaona, "Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production
   Technologies", arXiv:2408.08130, https://arxiv.org/abs/2408.08130. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08130.QuantizedModels

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Quantized Inner Product, Cost/Revenue Functions, and Duality (§4.3)

Formalization of Section 4.3 of Walter Briec, Stéphane Mussard, and Paola Ravelojaona,
*Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production Technologies*
(`arXiv:2408.08130`, CC BY 4.0), in Lean under standard Lean axioms. Publicly re-exports
`QuantizedModels` (and `QuantizedDistance`) for §4.1–§4.2.

## Main declarations

- `quantizedInner`, `quantizedCost`, `quantizedRevenue`: $\mathbb{Q}_\alpha$ inner product on
  $\mathbb{R}^d$, quantized cost function $C_{\mathbb{Q}_\alpha}(w, y, T)$, and quantized revenue
  function $R_{\mathbb{Q}_\alpha}(p, x, T)$.
- `withBotToEReal`, `withTopToEReal`, `quantizedInnerBot`, `quantizedInnerTop`,
  `quantizedCostBot`, `quantizedCostTop`, `quantizedRevenueBot`, `quantizedRevenueTop`:
  extended $\mathbb{M}_\alpha$-valued inner products, cost, and revenue functions.
- `transInput_eq_sInf_quantizedCost`, `transOutput_eq_sInf_quantizedRevenue`:
  Hahn–Banach cost and revenue duality theorems for all $\alpha \neq 0$ over interior real
  weights/prices.
- `transInput_eq_sInf_quantizedCostBot`, `transInput_eq_sInf_quantizedCostTop`,
  `transOutput_eq_sInf_quantizedRevenueBot`, `transOutput_eq_sInf_quantizedRevenueTop`:
  extended $\mathbb{M}_\alpha$-weight/price duality theorems for $\alpha > 0$ (`WithBot ℝ`) and
  $\alpha < 0$ (`WithTop ℝ`).
- Concrete non-vacuity and duality instantiations on `sampleData2D` for $\alpha = 1$ and
  $\alpha = -1$.

## Source correspondence

- §4.3: `quantizedInner`, `quantizedCost`, `quantizedRevenue`, `quantizedCostBot`,
  `quantizedCostTop`, `quantizedRevenueBot`, `quantizedRevenueTop`,
  `transInput_eq_sInf_quantizedCost`, `transOutput_eq_sInf_quantizedRevenue`, and their
  `WithBot`/`WithTop` counterparts.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2408_08130

/-! ### Part 3: Quantized Inner Product, Cost/Revenue Functions, and Duality (§4.3) -/

section QuantizedCostRevenueAndDuality

/-- The $\mathbb{Q}_\alpha$ quantized inner product on $\mathbb{R}^d$:
$\langle w, z \rangle_{\mathbb{Q}_\alpha} = \frac{1}{\alpha}\ln \sum_{i} e^{\alpha w_i}
e^{\alpha z_i}$. -/
noncomputable def quantizedInner {d : ℕ} (α : ℝ) (w z : Fin d → ℝ) : ℝ :=
  (1 / α) * Real.log (∑ i, Real.exp (α * w i) * Real.exp (α * z i))
theorem quantizedInner_def {d : ℕ} (α : ℝ) (w z : Fin d → ℝ) :
    quantizedInner α w z = (1 / α) * Real.log (∑ i, Real.exp (α * w i) * Real.exp (α * z i)) :=
  rfl

private lemma quantizedInner_sum_pos {d : ℕ} (hd : 1 ≤ d) (α : ℝ) (w z : Fin d → ℝ) :
    0 < ∑ i, Real.exp (α * w i) * Real.exp (α * z i) :=
  Finset.sum_pos (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩

lemma quantizedInner_add_const_left {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : α ≠ 0)
    (w z : Fin d → ℝ) (c : ℝ) :
    quantizedInner α (fun i ↦ w i + c) z = c + quantizedInner α w z := by
  have hS := quantizedInner_sum_pos hd α w z
  have hsum : ∑ i, Real.exp (α * (w i + c)) * Real.exp (α * z i) =
      Real.exp (α * c) * ∑ i, Real.exp (α * w i) * Real.exp (α * z i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, Real.exp_add]; ring
  rw [quantizedInner_def, quantizedInner_def, hsum, Real.log_mul (Real.exp_pos _).ne' hS.ne',
    Real.log_exp, mul_add]
  have h1 : (1 / α) * (α * c) = c := by field_simp [hα]
  linarith

lemma quantizedInner_shift_add {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : α ≠ 0)
    (w z : Fin d → ℝ) (δ : ℝ) :
    quantizedInner α w (fun i ↦ z i + δ) = δ + quantizedInner α w z := by
  have hS := quantizedInner_sum_pos hd α w z
  have hsum : ∑ i, Real.exp (α * w i) * Real.exp (α * (z i + δ)) =
      Real.exp (α * δ) * ∑ i, Real.exp (α * w i) * Real.exp (α * z i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, Real.exp_add]; ring
  rw [quantizedInner_def, quantizedInner_def, hsum, Real.log_mul (Real.exp_pos _).ne' hS.ne',
    Real.log_exp, mul_add]
  have h1 : (1 / α) * (α * δ) = δ := by field_simp [hα]
  linarith

lemma quantizedInner_shift_sub {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : α ≠ 0)
    (w z : Fin d → ℝ) (δ : ℝ) :
    quantizedInner α w (fun i ↦ z i - δ) = quantizedInner α w z - δ := by
  simp only [sub_eq_add_neg]
  rw [quantizedInner_shift_add hd hα w z (-δ), add_comm]

/-- Quantized cost function $C_{\mathbb{Q}_\alpha}(w, y, T) = \inf \{ \langle w, u
\rangle_{\mathbb{Q}_\alpha} : u \in L(y) \}$ valued in `EReal` ($+\infty$ when $L(y) =
\emptyset$). -/
noncomputable def quantizedCost {m n : ℕ} (α : ℝ) (w : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : EReal :=
  sInf {v : EReal | ∃ u ∈ inputCorr T y, v = (quantizedInner α w u : EReal)}
theorem quantizedCost_def {m n : ℕ} (α : ℝ) (w : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    quantizedCost α w y T =
      sInf {v : EReal | ∃ u ∈ inputCorr T y, v = (quantizedInner α w u : EReal)} := rfl

lemma quantizedCost_le_of_mem {m n : ℕ} (α : ℝ) (w : Fin m → ℝ) {u : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hu : u ∈ inputCorr T y) :
    quantizedCost α w y T ≤ (quantizedInner α w u : EReal) :=
  sInf_le ⟨u, hu, rfl⟩

/-- Quantized revenue function $R_{\mathbb{Q}_\alpha}(p, x, T) = \sup \{ \langle p, v
\rangle_{\mathbb{Q}_\alpha} : v \in P(x) \}$ valued in `EReal` ($-\infty$ when $P(x) =
\emptyset$). -/
noncomputable def quantizedRevenue {m n : ℕ} (α : ℝ) (p : Fin n → ℝ) (x : Fin m → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : EReal :=
  sSup {r : EReal | ∃ v ∈ outputCorr T x, r = (quantizedInner α p v : EReal)}
theorem quantizedRevenue_def {m n : ℕ} (α : ℝ) (p : Fin n → ℝ) (x : Fin m → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    quantizedRevenue α p x T =
      sSup {r : EReal | ∃ v ∈ outputCorr T x, r = (quantizedInner α p v : EReal)} := rfl

lemma le_quantizedRevenue_of_mem {m n : ℕ} (α : ℝ) (p : Fin n → ℝ) {x : Fin m → ℝ}
    {v : Fin n → ℝ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hv : v ∈ outputCorr T x) :
    (quantizedInner α p v : EReal) ≤ quantizedRevenue α p x T :=
  le_sSup ⟨v, hv, rfl⟩

/-- Embedding $\mathbb{M}_\alpha = \mathbb{R} \cup \{-\infty\}$ into `EReal`. -/
noncomputable def withBotToEReal : WithBot ℝ → EReal
  | ⊥ => ⊥
  | (r : ℝ) => (r : EReal)
@[simp] lemma withBotToEReal_bot : withBotToEReal ⊥ = ⊥ := rfl
@[simp] lemma withBotToEReal_coe (r : ℝ) : withBotToEReal (r : WithBot ℝ) = (r : EReal) := rfl

/-- Embedding $\mathbb{M}_\alpha = \mathbb{R} \cup \{+\infty\}$ into `EReal`. -/
noncomputable def withTopToEReal : WithTop ℝ → EReal
  | ⊤ => ⊤
  | (r : ℝ) => (r : EReal)
@[simp] lemma withTopToEReal_top : withTopToEReal ⊤ = ⊤ := rfl
@[simp] lemma withTopToEReal_coe (r : ℝ) : withTopToEReal (r : WithTop ℝ) = (r : EReal) := rfl

/-- $\mathbb{Q}_\alpha$ inner product on $\mathbb{M}_\alpha = \mathbb{R} \cup \{-\infty\}$
for $\alpha > 0$. -/
noncomputable def quantizedInnerBot {d : ℕ} (α : ℝ) (w : Fin d → WithBot ℝ) (z : Fin d → ℝ) :
    WithBot ℝ :=
  kpSumBot α (fun i ↦ w i + (z i : WithBot ℝ))
theorem quantizedInnerBot_def {d : ℕ} (α : ℝ) (w : Fin d → WithBot ℝ) (z : Fin d → ℝ) :
    quantizedInnerBot α w z = kpSumBot α (fun i ↦ w i + (z i : WithBot ℝ)) := rfl

/-- $\mathbb{Q}_\alpha$ inner product on $\mathbb{M}_\alpha = \mathbb{R} \cup \{+\infty\}$
for $\alpha < 0$. -/
noncomputable def quantizedInnerTop {d : ℕ} (α : ℝ) (w : Fin d → WithTop ℝ) (z : Fin d → ℝ) :
    WithTop ℝ :=
  kpSumTop α (fun i ↦ w i + (z i : WithTop ℝ))
theorem quantizedInnerTop_def {d : ℕ} (α : ℝ) (w : Fin d → WithTop ℝ) (z : Fin d → ℝ) :
    quantizedInnerTop α w z = kpSumTop α (fun i ↦ w i + (z i : WithTop ℝ)) := rfl

lemma quantizedInnerBot_coe {d : ℕ} (hd : 1 ≤ d) (α : ℝ) (w z : Fin d → ℝ) :
    quantizedInnerBot α (fun i ↦ (w i : WithBot ℝ)) z = WithBot.some (quantizedInner α w z) := by
  rw [quantizedInnerBot_def, kpSumBot_shift_eq_of_exists α ⟨⟨0, hd⟩, WithBot.coe_ne_bot⟩ z]
  simp [quantizedInner_def]

lemma quantizedInnerTop_coe {d : ℕ} (hd : 1 ≤ d) (α : ℝ) (w z : Fin d → ℝ) :
    quantizedInnerTop α (fun i ↦ (w i : WithTop ℝ)) z = WithTop.some (quantizedInner α w z) := by
  rw [quantizedInnerTop_def, kpSumTop_shift_eq_of_exists α ⟨⟨0, hd⟩, WithTop.coe_ne_top⟩ z]
  simp [quantizedInner_def]

/-- Quantized cost over extended weights $w \in \mathbb{M}_\alpha^m = (\mathbb{R} \cup
\{-\infty\})^m$ for $\alpha > 0$. -/
noncomputable def quantizedCostBot {m n : ℕ} (α : ℝ) (w : Fin m → WithBot ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : EReal :=
  sInf {v : EReal | ∃ u ∈ inputCorr T y, v = withBotToEReal (quantizedInnerBot α w u)}
theorem quantizedCostBot_def {m n : ℕ} (α : ℝ) (w : Fin m → WithBot ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    quantizedCostBot α w y T =
      sInf {v : EReal | ∃ u ∈ inputCorr T y, v = withBotToEReal (quantizedInnerBot α w u)} := rfl

/-- Quantized cost over extended weights $w \in \mathbb{M}_\alpha^m = (\mathbb{R} \cup
\{+\infty\})^m$ for $\alpha < 0$. -/
noncomputable def quantizedCostTop {m n : ℕ} (α : ℝ) (w : Fin m → WithTop ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : EReal :=
  sInf {v : EReal | ∃ u ∈ inputCorr T y, v = withTopToEReal (quantizedInnerTop α w u)}
theorem quantizedCostTop_def {m n : ℕ} (α : ℝ) (w : Fin m → WithTop ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    quantizedCostTop α w y T =
      sInf {v : EReal | ∃ u ∈ inputCorr T y, v = withTopToEReal (quantizedInnerTop α w u)} := rfl

/-- Quantized revenue over extended prices $p \in \mathbb{M}_\alpha^n =
(\mathbb{R} \cup \{-\infty\})^n$ for $\alpha > 0$. -/
noncomputable def quantizedRevenueBot {m n : ℕ} (α : ℝ) (p : Fin n → WithBot ℝ) (x : Fin m → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : EReal :=
  sSup {r : EReal | ∃ v ∈ outputCorr T x, r = withBotToEReal (quantizedInnerBot α p v)}
theorem quantizedRevenueBot_def {m n : ℕ} (α : ℝ) (p : Fin n → WithBot ℝ) (x : Fin m → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    quantizedRevenueBot α p x T =
      sSup {r : EReal | ∃ v ∈ outputCorr T x, r = withBotToEReal (quantizedInnerBot α p v)} :=
  rfl

/-- Quantized revenue over extended prices $p \in \mathbb{M}_\alpha^n =
(\mathbb{R} \cup \{+\infty\})^n$ for $\alpha < 0$. -/
noncomputable def quantizedRevenueTop {m n : ℕ} (α : ℝ) (p : Fin n → WithTop ℝ) (x : Fin m → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : EReal :=
  sSup {r : EReal | ∃ v ∈ outputCorr T x, r = withTopToEReal (quantizedInnerTop α p v)}
theorem quantizedRevenueTop_def {m n : ℕ} (α : ℝ) (p : Fin n → WithTop ℝ) (x : Fin m → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    quantizedRevenueTop α p x T =
      sSup {r : EReal | ∃ v ∈ outputCorr T x, r = withTopToEReal (quantizedInnerTop α p v)} :=
  rfl

lemma quantizedCostBot_coe {m n : ℕ} (hm : 1 ≤ m) (α : ℝ) (w : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    quantizedCostBot α (fun i ↦ (w i : WithBot ℝ)) y T = quantizedCost α w y T := by
  simp only [quantizedCostBot_def, quantizedCost_def, quantizedInnerBot_coe hm]; rfl

lemma quantizedCostTop_coe {m n : ℕ} (hm : 1 ≤ m) (α : ℝ) (w : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    quantizedCostTop α (fun i ↦ (w i : WithTop ℝ)) y T = quantizedCost α w y T := by
  simp only [quantizedCostTop_def, quantizedCost_def, quantizedInnerTop_coe hm]; rfl

lemma quantizedRevenueBot_coe {m n : ℕ} (hn : 1 ≤ n) (α : ℝ) (p : Fin n → ℝ) (x : Fin m → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    quantizedRevenueBot α (fun j ↦ (p j : WithBot ℝ)) x T = quantizedRevenue α p x T := by
  simp only [quantizedRevenueBot_def, quantizedRevenue_def, quantizedInnerBot_coe hn]; rfl

lemma quantizedRevenueTop_coe {m n : ℕ} (hn : 1 ≤ n) (α : ℝ) (p : Fin n → ℝ) (x : Fin m → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    quantizedRevenueTop α (fun j ↦ (p j : WithTop ℝ)) x T = quantizedRevenue α p x T := by
  simp only [quantizedRevenueTop_def, quantizedRevenue_def, quantizedInnerTop_coe hn]; rfl

private lemma ereal_le_of_forall_le_add_eps {a : EReal} {d₀ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((d₀ + ε : ℝ) : EReal)) : a ≤ (d₀ : EReal) := by
  cases a using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    rw [EReal.coe_le_coe_iff]; by_contra hgt; push Not at hgt
    have h1 := h ((r - d₀) / 2) (by linarith)
    rw [EReal.coe_le_coe_iff] at h1; linarith
  | top => exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))

private lemma transInput_le_sub_quantizedCost {m n : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α ≠ 0)
    (w : Fin m → ℝ) {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hmem : (x, y) ∈ T) :
    transInput x y T ≤ (quantizedInner α w x : EReal) - quantizedCost α w y T := by
  have hC_ntop : quantizedCost α w y T ≠ ⊤ := fun ht ↦ by
    have := (quantizedCost_le_of_mem α w hmem).trans_eq' ht
    exact absurd this (not_le_of_gt (EReal.coe_lt_top _))
  rcases eq_or_ne (quantizedCost α w y T) ⊥ with hbot | hnbot
  · rw [hbot, sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  · refine sSup_le fun _ ⟨delta, hd, hmem_d⟩ ↦ hd ▸ ?_
    have hle := quantizedCost_le_of_mem α w (u := fun i ↦ x i - delta) hmem_d
    rw [quantizedInner_shift_sub hm hα, EReal.coe_sub] at hle
    exact (EReal.le_sub_iff_add_le (Or.inl hnbot) (Or.inl hC_ntop)).mpr
      ((EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
        (Or.inl (EReal.coe_ne_top _))).mp hle |>.trans' (by rw [add_comm]))

private lemma transInput_le_sub_quantizedCostBot {m n : ℕ} {α : ℝ} (hα : 0 < α)
    {w : Fin m → WithBot ℝ} (hw0 : quantizedInnerBot α w 0 = 0) {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hT : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant n)
    (hmem : (x, y) ∈ T) :
    transInput x y T ≤
      withBotToEReal (quantizedInnerBot α w x) - quantizedCostBot α w y T := by
  have hsum1 : ∑ i, expBotAlpha α (w i) = 1 := by
    rw [quantizedInnerBot_def] at hw0
    simpa [expBotAlpha_add] using (kpSumBot_eq_zero_iff hα.ne' _).mp hw0
  obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ ⊥ := by
    by_contra hne; push Not at hne
    have hz : ∑ i, expBotAlpha α (w i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hne i]
    linarith
  have hC_ge0 : (0 : EReal) ≤ quantizedCostBot α w y T := by
    refine le_sInf ?_; rintro _ ⟨u, hu, rfl⟩
    rw [quantizedInnerBot_def, kpSumBot_shift_eq_of_exists α ⟨i₀, hi₀⟩ u, withBotToEReal_coe,
      ← EReal.coe_zero, EReal.coe_le_coe_iff]
    refine mul_nonneg (one_div_nonneg.mpr hα.le) (Real.log_nonneg ?_)
    calc (1 : ℝ) = ∑ i, expBotAlpha α (w i) * 1 := by simp [hsum1]
      _ ≤ ∑ i, expBotAlpha α (w i) * Real.exp (α * u i) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hα.le ((hT hu).1 i)))
            (expBotAlpha_nonneg α _)
  have hC_nbot : quantizedCostBot α w y T ≠ ⊥ :=
    fun h ↦ absurd (h ▸ hC_ge0) (by simp)
  have hC_ntop : quantizedCostBot α w y T ≠ ⊤ := fun ht ↦ by
    have hle : quantizedCostBot α w y T ≤ withBotToEReal (quantizedInnerBot α w x) :=
      sInf_le ⟨x, hmem, rfl⟩
    rw [quantizedInnerBot_def, kpSumBot_shift_eq_of_exists α ⟨i₀, hi₀⟩ x, withBotToEReal_coe] at hle
    exact absurd (ht ▸ hle) (not_le_of_gt (EReal.coe_lt_top _))
  refine sSup_le fun _ ⟨delta, hd, hmem_d⟩ ↦ hd ▸ ?_
  have hle : quantizedCostBot α w y T ≤
      withBotToEReal (quantizedInnerBot α w (fun i ↦ x i - delta)) :=
    sInf_le ⟨_, hmem_d, rfl⟩
  rw [quantizedInnerBot_def, kpSumBot_shift_eq_of_exists α ⟨i₀, hi₀⟩ (fun i ↦ x i - delta),
    withBotToEReal_coe] at hle
  have hS := sum_mul_exp_pos (fun i ↦ expBotAlpha_nonneg α (w i)) (by
    cases hwi : w i₀ using WithBot.recBotCoe with
    | bot => exact absurd hwi hi₀
    | coe r => exact ⟨i₀, by simp [hwi, Real.exp_pos]⟩) (fun i ↦ α * x i)
  have hsum_eq : ∑ i, expBotAlpha α (w i) * Real.exp (α * (x i - delta)) =
      Real.exp (-α * delta) * ∑ i, expBotAlpha α (w i) * Real.exp (α * x i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ha : α * (x i - delta) = -α * delta + α * x i := by ring
    rw [ha, Real.exp_add]; ring
  have hval : (1 / α) * Real.log (∑ i, expBotAlpha α (w i) * Real.exp (α * (x i - delta))) =
      (1 / α) * Real.log (∑ i, expBotAlpha α (w i) * Real.exp (α * x i)) - delta := by
    rw [hsum_eq, Real.log_mul (Real.exp_pos _).ne' hS.ne', Real.log_exp, mul_add]
    have : (1 / α) * (-α * delta) = -delta := by field_simp [hα.ne']
    linarith
  rw [hval, EReal.coe_sub] at hle
  have hwx : withBotToEReal (quantizedInnerBot α w x) =
      (((1 / α) * Real.log (∑ i, expBotAlpha α (w i) * Real.exp (α * x i)) : ℝ) : EReal) := by
    rw [quantizedInnerBot_def, kpSumBot_shift_eq_of_exists α ⟨i₀, hi₀⟩ x, withBotToEReal_coe]
  rw [hwx]
  exact (EReal.le_sub_iff_add_le (Or.inl hC_nbot) (Or.inl hC_ntop)).mpr
    ((EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).mp hle |>.trans' (by rw [add_comm]))

private lemma transInput_le_sub_quantizedCostTop {m n : ℕ} {α : ℝ} (hα : α < 0)
    {w : Fin m → WithTop ℝ} (hw0 : quantizedInnerTop α w 0 = 0) {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hT : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant n)
    (hmem : (x, y) ∈ T) :
    transInput x y T ≤
      withTopToEReal (quantizedInnerTop α w x) - quantizedCostTop α w y T := by
  have hsum1 : ∑ i, expTopAlpha α (w i) = 1 := by
    rw [quantizedInnerTop_def] at hw0
    simpa [expTopAlpha_add] using (kpSumTop_eq_zero_iff hα.ne _).mp hw0
  obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ ⊤ := by
    by_contra hne; push Not at hne
    have hz : ∑ i, expTopAlpha α (w i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hne i]
    linarith
  have hC_ge0 : (0 : EReal) ≤ quantizedCostTop α w y T := by
    refine le_sInf ?_; rintro _ ⟨u, hu, rfl⟩
    rw [quantizedInnerTop_def, kpSumTop_shift_eq_of_exists α ⟨i₀, hi₀⟩ u, withTopToEReal_coe,
      ← EReal.coe_zero, EReal.coe_le_coe_iff]
    refine mul_nonneg_of_nonpos_of_nonpos (one_div_nonpos.mpr hα.le) (Real.log_nonpos ?_ ?_)
    · exact (sum_mul_exp_pos (fun i ↦ expTopAlpha_nonneg α (w i)) (by
        cases hwi : w i₀ using WithTop.recTopCoe with
        | top => exact absurd hwi hi₀
        | coe _ => exact ⟨i₀, by simp [hwi, Real.exp_pos]⟩) (fun i ↦ α * u i)).le
    · calc ∑ i, expTopAlpha α (w i) * Real.exp (α * u i)
          ≤ ∑ i, expTopAlpha α (w i) * 1 := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg hα.le ((hT hu).1 i))) (expTopAlpha_nonneg α _)
        _ = 1 := by simp [hsum1]
  have hC_nbot : quantizedCostTop α w y T ≠ ⊥ := fun h ↦ absurd (h ▸ hC_ge0) (by simp)
  have hC_ntop : quantizedCostTop α w y T ≠ ⊤ := fun ht ↦ by
    have hle : quantizedCostTop α w y T ≤ withTopToEReal (quantizedInnerTop α w x) :=
      sInf_le ⟨x, hmem, rfl⟩
    rw [quantizedInnerTop_def, kpSumTop_shift_eq_of_exists α ⟨i₀, hi₀⟩ x, withTopToEReal_coe] at hle
    exact absurd (ht ▸ hle) (not_le_of_gt (EReal.coe_lt_top _))
  refine sSup_le fun _ ⟨delta, hd, hmem_d⟩ ↦ hd ▸ ?_
  have hle : quantizedCostTop α w y T ≤
      withTopToEReal (quantizedInnerTop α w (fun i ↦ x i - delta)) :=
    sInf_le ⟨_, hmem_d, rfl⟩
  rw [quantizedInnerTop_def, kpSumTop_shift_eq_of_exists α ⟨i₀, hi₀⟩ (fun i ↦ x i - delta),
    withTopToEReal_coe] at hle
  have hS := sum_mul_exp_pos (fun i ↦ expTopAlpha_nonneg α (w i)) (by
    cases hwi : w i₀ using WithTop.recTopCoe with
    | top => exact absurd hwi hi₀
    | coe _ => exact ⟨i₀, by simp [hwi, Real.exp_pos]⟩) (fun i ↦ α * x i)
  have hsum_eq : ∑ i, expTopAlpha α (w i) * Real.exp (α * (x i - delta)) =
      Real.exp (-α * delta) * ∑ i, expTopAlpha α (w i) * Real.exp (α * x i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ha : α * (x i - delta) = -α * delta + α * x i := by ring
    rw [ha, Real.exp_add]; ring
  have hval : (1 / α) * Real.log (∑ i, expTopAlpha α (w i) * Real.exp (α * (x i - delta))) =
      (1 / α) * Real.log (∑ i, expTopAlpha α (w i) * Real.exp (α * x i)) - delta := by
    rw [hsum_eq, Real.log_mul (Real.exp_pos _).ne' hS.ne', Real.log_exp, mul_add]
    have : (1 / α) * (-α * delta) = -delta := by field_simp [hα.ne]
    linarith
  rw [hval, EReal.coe_sub] at hle
  have hwx : withTopToEReal (quantizedInnerTop α w x) =
      (((1 / α) * Real.log (∑ i, expTopAlpha α (w i) * Real.exp (α * x i)) : ℝ) : EReal) := by
    rw [quantizedInnerTop_def, kpSumTop_shift_eq_of_exists α ⟨i₀, hi₀⟩ x, withTopToEReal_coe]
  rw [hwx]
  exact (EReal.le_sub_iff_add_le (Or.inl hC_nbot) (Or.inl hC_ntop)).mpr
    ((EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).mp hle |>.trans' (by rw [add_comm]))

private lemma transOutput_le_quantizedRevenue_sub {m n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ≠ 0)
    (p : Fin n → ℝ) {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (_hmem : (x, y) ∈ T) :
    transOutput x y T ≤ quantizedRevenue α p x T - (quantizedInner α p y : EReal) := by
  refine sSup_le fun _ ⟨delta, hd, hmem_d⟩ ↦ hd ▸ ?_
  have hle := le_quantizedRevenue_of_mem α p (v := fun j ↦ y j + delta) hmem_d
  rw [quantizedInner_shift_add hn hα, EReal.coe_add] at hle
  exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))).mpr (by simpa [add_comm] using hle)

private lemma transOutput_le_quantizedRevenueBot_sub {m n : ℕ} {α : ℝ} (hα : 0 < α)
    {p : Fin n → WithBot ℝ} (hp0 : quantizedInnerBot α p 0 = 0) {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (_hmem : (x, y) ∈ T) :
    transOutput x y T ≤
      quantizedRevenueBot α p x T - withBotToEReal (quantizedInnerBot α p y) := by
  have hsum1 : ∑ j, expBotAlpha α (p j) = 1 := by
    rw [quantizedInnerBot_def] at hp0
    simpa [expBotAlpha_add] using (kpSumBot_eq_zero_iff hα.ne' _).mp hp0
  obtain ⟨j₀, hj₀⟩ : ∃ j, p j ≠ ⊥ := by
    by_contra hne; push Not at hne
    have hz : ∑ j, expBotAlpha α (p j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hne j]
    linarith
  have hS := sum_mul_exp_pos (fun j ↦ expBotAlpha_nonneg α (p j)) (by
    cases hpj : p j₀ using WithBot.recBotCoe with
    | bot => exact absurd hpj hj₀
    | coe _ => exact ⟨j₀, by simp [hpj, Real.exp_pos]⟩) (fun j ↦ α * y j)
  have hpy : withBotToEReal (quantizedInnerBot α p y) =
      (((1 / α) * Real.log (∑ j, expBotAlpha α (p j) * Real.exp (α * y j)) : ℝ) : EReal) := by
    rw [quantizedInnerBot_def, kpSumBot_shift_eq_of_exists α ⟨j₀, hj₀⟩ y, withBotToEReal_coe]
  rw [hpy]
  refine sSup_le fun _ ⟨delta, hd, hmem_d⟩ ↦ hd ▸ ?_
  have hle : withBotToEReal (quantizedInnerBot α p (fun j ↦ y j + delta)) ≤
      quantizedRevenueBot α p x T := le_sSup ⟨_, hmem_d, rfl⟩
  rw [quantizedInnerBot_def, kpSumBot_shift_eq_of_exists α ⟨j₀, hj₀⟩ (fun j ↦ y j + delta),
    withBotToEReal_coe] at hle
  have hsum_eq : ∑ j, expBotAlpha α (p j) * Real.exp (α * (y j + delta)) =
      Real.exp (α * delta) * ∑ j, expBotAlpha α (p j) * Real.exp (α * y j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_add, Real.exp_add]; ring
  have hval : (1 / α) * Real.log (∑ j, expBotAlpha α (p j) * Real.exp (α * (y j + delta))) =
      delta + (1 / α) * Real.log (∑ j, expBotAlpha α (p j) * Real.exp (α * y j)) := by
    rw [hsum_eq, Real.log_mul (Real.exp_pos _).ne' hS.ne', Real.log_exp, mul_add]
    have : (1 / α) * (α * delta) = delta := by field_simp [hα.ne']
    linarith
  rw [hval, EReal.coe_add] at hle
  exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))).mpr hle

private lemma transOutput_le_quantizedRevenueTop_sub {m n : ℕ} {α : ℝ} (hα : α < 0)
    {p : Fin n → WithTop ℝ} (hp0 : quantizedInnerTop α p 0 = 0) {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (_hmem : (x, y) ∈ T) :
    transOutput x y T ≤
      quantizedRevenueTop α p x T - withTopToEReal (quantizedInnerTop α p y) := by
  have hsum1 : ∑ j, expTopAlpha α (p j) = 1 := by
    rw [quantizedInnerTop_def] at hp0
    simpa [expTopAlpha_add] using (kpSumTop_eq_zero_iff hα.ne _).mp hp0
  obtain ⟨j₀, hj₀⟩ : ∃ j, p j ≠ ⊤ := by
    by_contra hne; push Not at hne
    have hz : ∑ j, expTopAlpha α (p j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hne j]
    linarith
  have hS := sum_mul_exp_pos (fun j ↦ expTopAlpha_nonneg α (p j)) (by
    cases hpj : p j₀ using WithTop.recTopCoe with
    | top => exact absurd hpj hj₀
    | coe _ => exact ⟨j₀, by simp [hpj, Real.exp_pos]⟩) (fun j ↦ α * y j)
  have hpy : withTopToEReal (quantizedInnerTop α p y) =
      (((1 / α) * Real.log (∑ j, expTopAlpha α (p j) * Real.exp (α * y j)) : ℝ) : EReal) := by
    rw [quantizedInnerTop_def, kpSumTop_shift_eq_of_exists α ⟨j₀, hj₀⟩ y, withTopToEReal_coe]
  rw [hpy]
  refine sSup_le fun _ ⟨delta, hd, hmem_d⟩ ↦ hd ▸ ?_
  have hle : withTopToEReal (quantizedInnerTop α p (fun j ↦ y j + delta)) ≤
      quantizedRevenueTop α p x T := le_sSup ⟨_, hmem_d, rfl⟩
  rw [quantizedInnerTop_def, kpSumTop_shift_eq_of_exists α ⟨j₀, hj₀⟩ (fun j ↦ y j + delta),
    withTopToEReal_coe] at hle
  have hsum_eq : ∑ j, expTopAlpha α (p j) * Real.exp (α * (y j + delta)) =
      Real.exp (α * delta) * ∑ j, expTopAlpha α (p j) * Real.exp (α * y j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_add, Real.exp_add]; ring
  have hval : (1 / α) * Real.log (∑ j, expTopAlpha α (p j) * Real.exp (α * (y j + delta))) =
      delta + (1 / α) * Real.log (∑ j, expTopAlpha α (p j) * Real.exp (α * y j)) := by
    rw [hsum_eq, Real.log_mul (Real.exp_pos _).ne' hS.ne', Real.log_exp, mul_add]
    have : (1 / α) * (α * delta) = delta := by field_simp [hα.ne]
    linarith
  rw [hval, EReal.coe_add] at hle
  exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))).mpr hle

private lemma strongDual_pi_apply {d : ℕ} (f : StrongDual ℝ (Fin d → ℝ)) (z : Fin d → ℝ) :
    f z = ∑ i : Fin d, f (Pi.single i 1) * z i := by
  have hz : z = ∑ i : Fin d, z i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  calc f z = f (∑ i : Fin d, z i • Pi.single i (1 : ℝ)) := by rw [← hz]
    _ = ∑ i : Fin d, z i * f (Pi.single i 1) := by simp [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i : Fin d, f (Pi.single i 1) * z i := Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma sigmaInvMap_coord_duality {d : ℕ} {α : ℝ} (hα : α ≠ 0) {y : Fin d → ℝ}
    (hy : ∀ i, 0 < y i) (i : Fin d) : sigmaInvMap α y i = (1 / α) * Real.log (y i) := by
  have h := congr_fun (sigmaMap_sigmaInvMap hα hy) i
  rw [sigmaMap_apply] at h
  have hlog := congrArg Real.log h
  rw [Real.log_exp] at hlog
  rw [← hlog]; field_simp [hα]

private lemma isOpen_all_pos (d : ℕ) : IsOpen {w : Fin d → ℝ | ∀ j, 0 < w j} := by
  have h : {w : Fin d → ℝ | ∀ j, 0 < w j} =
      ⋂ j : Fin d, (fun w : Fin d → ℝ ↦ w j) ⁻¹' Set.Ioi 0 := by ext w; simp
  rw [h]; exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)

private lemma continuousOn_sigmaInvMap {d : ℕ} {α : ℝ} (hα : α ≠ 0) :
    ContinuousOn (sigmaInvMap (d := d) α) {z | ∀ i, 0 < z i} := by
  refine continuousOn_pi.mpr fun i z hz ↦ ?_
  have hcont : ContinuousAt (fun w : Fin d → ℝ ↦ (1 / α) * Real.log (w i)) z :=
    continuousAt_const.mul ((continuousAt_apply i z).log (hz i).ne')
  refine (hcont.continuousWithinAt).congr (fun w hw ↦ sigmaInvMap_coord_duality hα hw i)
    (sigmaInvMap_coord_duality hα hz i)

private lemma sum_strongDual_add_mul_sigmaMap {d : ℕ} (f : StrongDual ℝ (Fin d → ℝ))
    (α : ℝ) (z : Fin d → ℝ) (η : ℝ) :
    ∑ i, (f (Pi.single i 1) + η) * sigmaMap α z i =
      f (sigmaMap α z) + η * ∑ i, sigmaMap α z i := by
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [strongDual_pi_apply f (sigmaMap α z)]

private lemma sum_neg_strongDual_add_mul_sigmaMap {d : ℕ} (f : StrongDual ℝ (Fin d → ℝ))
    (α : ℝ) (z : Fin d → ℝ) (η : ℝ) :
    ∑ i, (-f (Pi.single i 1) + η) * sigmaMap α z i =
      -f (sigmaMap α z) + η * ∑ i, sigmaMap α z i := by
  simp only [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [strongDual_pi_apply f (sigmaMap α z)]

private lemma exists_weight_sep_inputCorr {m n : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α ≠ 0)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} [hT : IsProductionTech T]
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hconv : IsQAlphaConvex α (inputCorr T y))
    (hx_not : x ∉ inputCorr T y) (hne : (inputCorr T y).Nonempty) :
    ∃ w : Fin m → ℝ, quantizedInner α w 0 = 0 ∧
      ∀ u ∈ inputCorr T y, quantizedInner α w x < quantizedInner α w u := by
  classical
  let K : Set (Fin m → ℝ) := sigmaMap α '' inputCorr T y
  have hK_conv : Convex ℝ K := hconv
  have hx_not_cl : sigmaMap α x ∉ closure K := by
    rintro hmem_cl
    obtain ⟨z_seq, hz_mem, hz_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
    choose u hu_mem hu_eq using hz_mem
    have hpos : ∀ i, 0 < sigmaMap α x i := fun i ↦ Real.exp_pos _
    have hu_lim : Tendsto u atTop (𝓝 x) := by
      have h1 : Tendsto (fun r ↦ sigmaInvMap α (z_seq r)) atTop
          (𝓝 (sigmaInvMap α (sigmaMap α x))) :=
        ((continuousOn_sigmaInvMap hα).continuousAt
          ((isOpen_all_pos m).mem_nhds hpos)).tendsto.comp hz_lim
      have hseq : (fun r ↦ sigmaInvMap α (z_seq r)) = u := funext fun r ↦ by
        rw [← hu_eq r, sigmaInvMap_sigmaMap hα]
      rwa [hseq, sigmaInvMap_sigmaMap hα] at h1
    have hxy : (x, y) ∈ T := hT.isClosed.mem_of_tendsto (hu_lim.prodMk_nhds tendsto_const_nhds)
      (Eventually.of_forall hu_mem)
    exact hx_not hxy
  have hsep : ∃ c : Fin m → ℝ, (∀ i, 0 < c i) ∧
      ∀ u ∈ inputCorr T y,
        (1 / α) * Real.log (∑ i, c i * sigmaMap α x i) <
          (1 / α) * Real.log (∑ i, c i * sigmaMap α u i) := by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · let S : Set (Fin m → ℝ) := closure K - nonnegOrthant m
      have hK_sub_box : closure K ⊆ Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
        refine closure_minimal (fun z ⟨u, hu, hzu⟩ i _ ↦ ?_)
          (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
        rw [← hzu, sigmaMap_apply]
        exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg hneg.le ((hT.subset_nonnegOrthant hu).1 i))⟩
      have hK_compact : IsCompact (closure K) :=
        (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
          isClosed_closure hK_sub_box
      have hS_closed : IsClosed S := by
        have : S = closure K + (-nonnegOrthant m) := sub_eq_add_neg _ _
        rw [this]
        exact ((isClosed_nonnegOrthant m).neg).add_left_of_isCompact hK_compact
      have hS_conv : Convex ℝ S := hK_conv.closure.sub (convex_nonnegOrthant m)
      have hx_not_S : sigmaMap α x ∉ S := by
        rintro ⟨z, hz_cl, k, hk_nn, hzk⟩
        have hz_pos : ∀ i, 0 < z i := fun i ↦ by
          have := congr_fun hzk i; simp only [Pi.sub_apply, sigmaMap_apply] at this
          linarith [Real.exp_pos (α * x i), hk_nn i]
        obtain ⟨z_seq, hz_mem, hz_lim⟩ := mem_closure_iff_seq_limit.mp hz_cl
        choose u hu_mem hu_eq using hz_mem
        let u₀ := sigmaInvMap α z
        have hu_lim : Tendsto u atTop (𝓝 u₀) := by
          have h1 : Tendsto (fun r ↦ sigmaInvMap α (z_seq r)) atTop (𝓝 (sigmaInvMap α z)) :=
            ((continuousOn_sigmaInvMap hα).continuousAt
              ((isOpen_all_pos m).mem_nhds hz_pos)).tendsto.comp hz_lim
          have hseq : (fun r ↦ sigmaInvMap α (z_seq r)) = u := funext fun r ↦ by
            rw [← hu_eq r, sigmaInvMap_sigmaMap hα]
          rwa [hseq] at h1
        have hu₀_mem : u₀ ∈ inputCorr T y := hT.isClosed.mem_of_tendsto
          (hu_lim.prodMk_nhds tendsto_const_nhds) (Eventually.of_forall hu_mem)
        have hx_nn : x ∈ nonnegOrthant m := fun i ↦ by
          have h1 : sigmaMap α x i ≤ z i := by
            have := congr_fun hzk i; simp only [Pi.sub_apply] at this; linarith [hk_nn i]
          have h2 : z i ≤ 1 := (hK_sub_box hz_cl i trivial).2
          have h3 : Real.exp (α * x i) ≤ 1 := h1.trans h2
          exact nonneg_of_mul_nonpos_right (Real.exp_le_one_iff.mp h3) hneg
        have hle_u₀ : ∀ i, u₀ i ≤ x i := fun i ↦ by
          have h1 : sigmaMap α x i ≤ z i := by
            have := congr_fun hzk i; simp only [Pi.sub_apply] at this; linarith [hk_nn i]
          have hlog : Real.log (sigmaMap α x i) ≤ Real.log (z i) :=
            Real.log_le_log (Real.exp_pos _) h1
          have h3 := mul_le_mul_of_nonpos_left hlog (one_div_nonpos.mpr hneg.le)
          dsimp only [u₀]; rw [sigmaInvMap_coord_duality hα hz_pos i]
          simpa [sigmaMap_apply, Real.log_exp, ← mul_assoc, inv_mul_cancel₀ hα] using h3
        exact hx_not (hT.mono_mem hu₀_mem hx_nn (hT.subset_nonnegOrthant hu₀_mem).2 hle_u₀
          fun _ ↦ le_rfl)
      obtain ⟨f, γ, hfS, hfx⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hx_not_S
      have hc_nn : ∀ i, 0 ≤ f (Pi.single i 1) := fun i ↦ by
        obtain ⟨u₀, hu₀⟩ := hne
        by_contra hlt; push Not at hlt
        have hfu₀ : f (sigmaMap α u₀) < γ := hfS _
          ⟨sigmaMap α u₀, subset_closure ⟨u₀, hu₀, rfl⟩, 0, fun _ ↦ le_rfl, sub_zero _⟩
        let t := (γ - f (sigmaMap α u₀) + 1) / (-f (Pi.single i 1))
        have ht_nn : 0 ≤ t := div_nonneg (by linarith) (neg_pos.mpr hlt).le
        have hmemS : sigmaMap α u₀ - t • Pi.single i (1 : ℝ) ∈ S :=
          ⟨sigmaMap α u₀, subset_closure ⟨u₀, hu₀, rfl⟩, t • Pi.single i (1 : ℝ), fun j ↦ by
            by_cases hji : j = i
            · simp [hji, ht_nn]
            · simp [hji], rfl⟩
        have hlt_γ := hfS _ hmemS
        rw [map_sub, map_smul, smul_eq_mul] at hlt_γ
        have heq : t * f (Pi.single i 1) = -(γ - f (sigmaMap α u₀) + 1) := by
          dsimp only [t]; field_simp [hlt.ne]
        linarith
      let m_pos : ℝ := m
      have hm_pos : 0 < m_pos := Nat.cast_pos.mpr hm
      let η : ℝ := (f (sigmaMap α x) - γ) / (2 * m_pos)
      have hη_pos : 0 < η := div_pos (sub_pos.mpr hfx) (by positivity)
      refine ⟨fun i ↦ f (Pi.single i 1) + η, fun i ↦ add_pos_of_nonneg_of_pos (hc_nn i) hη_pos,
        fun u hu ↦ ?_⟩
      have hu_le : ∑ i, sigmaMap α u i ≤ m_pos := by
        calc ∑ i : Fin m, sigmaMap α u i ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le
                ((hT.subset_nonnegOrthant hu).1 i))
          _ = m_pos := by simp [m_pos]
      have hx_pos : 0 < ∑ i, sigmaMap α x i :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      have hf_u : f (sigmaMap α u) < γ := hfS _ ⟨sigmaMap α u, subset_closure ⟨u, hu, rfl⟩,
        0, fun _ ↦ le_rfl, sub_zero _⟩
      have hηm : η * m_pos = (f (sigmaMap α x) - γ) / 2 := by
        dsimp only [η]; field_simp [hm_pos.ne']
      have hsum_lt : ∑ i, (f (Pi.single i 1) + η) * sigmaMap α u i <
          ∑ i, (f (Pi.single i 1) + η) * sigmaMap α x i := by
        rw [sum_strongDual_add_mul_sigmaMap, sum_strongDual_add_mul_sigmaMap]
        have h1 : η * ∑ i, sigmaMap α u i ≤ η * m_pos := mul_le_mul_of_nonneg_left hu_le hη_pos.le
        have h2 : 0 ≤ η * ∑ i, sigmaMap α x i := mul_nonneg hη_pos.le hx_pos.le
        linarith
      have hsum_pos_u : 0 < ∑ i, (f (Pi.single i 1) + η) * sigmaMap α u i :=
        Finset.sum_pos (fun i _ ↦ mul_pos (add_pos_of_nonneg_of_pos (hc_nn i) hη_pos)
          (Real.exp_pos _)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      exact mul_lt_mul_of_neg_left (Real.log_lt_log hsum_pos_u hsum_lt) (one_div_neg.mpr hneg)
    · have hK_closed : IsClosed K := by
        refine IsSeqClosed.isClosed fun z_seq z hz_mem hz_lim ↦ ?_
        choose u hu_mem hu_eq using hz_mem
        have hz_ge1 : ∀ i, 1 ≤ z i := fun i ↦
          le_of_tendsto_of_tendsto tendsto_const_nhds ((tendsto_pi_nhds.mp hz_lim) i)
            (Eventually.of_forall fun r ↦ by
              dsimp only; rw [← hu_eq r, sigmaMap_apply]
              exact Real.one_le_exp (mul_nonneg hpos.le ((hT.subset_nonnegOrthant (hu_mem r)).1 i)))
        have hz_pos : ∀ i, 0 < z i := fun i ↦ zero_lt_one.trans_le (hz_ge1 i)
        let u₀ := sigmaInvMap α z
        have hu_lim : Tendsto u atTop (𝓝 u₀) := by
          have h1 : Tendsto (fun r ↦ sigmaInvMap α (z_seq r)) atTop (𝓝 (sigmaInvMap α z)) :=
            ((continuousOn_sigmaInvMap hα).continuousAt
              ((isOpen_all_pos m).mem_nhds hz_pos)).tendsto.comp hz_lim
          have hseq : (fun r ↦ sigmaInvMap α (z_seq r)) = u := funext fun r ↦ by
            rw [← hu_eq r, sigmaInvMap_sigmaMap hα]
          rwa [hseq] at h1
        have hu₀_mem : u₀ ∈ inputCorr T y := hT.isClosed.mem_of_tendsto
          (hu_lim.prodMk_nhds tendsto_const_nhds) (Eventually.of_forall hu_mem)
        exact ⟨u₀, hu₀_mem, sigmaMap_sigmaInvMap hα hz_pos⟩
      have hx_not_K : sigmaMap α x ∉ K := fun h ↦ by
        obtain ⟨u, hu, heq⟩ := h
        exact hx_not (sigmaMap_injective hα heq ▸ hu)
      obtain ⟨f, γ, hfx, hfK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hx_not_K
      have hc_nn : ∀ i, 0 ≤ f (Pi.single i 1) := fun i ↦ by
        obtain ⟨u₀, hu₀⟩ := hne
        by_contra hlt; push Not at hlt
        have hlim : Tendsto (fun t : ℝ ↦ Real.exp (α * (u₀ i + t)) - Real.exp (α * u₀ i))
            atTop atTop :=
          (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hpos
            (tendsto_const_nhds.add_atTop tendsto_id))).atTop_add tendsto_const_nhds
        have hevent : ∀ᶠ t : ℝ in atTop, γ < f (sigmaMap α u₀) +
            (Real.exp (α * (u₀ i + t)) - Real.exp (α * u₀ i)) * f (Pi.single i 1) := by
          refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
          let u_t : Fin m → ℝ := fun j ↦ if j = i then u₀ i + t else u₀ j
          have hu_t : u_t ∈ inputCorr T y := hT.mono_mem hu₀
            (fun j ↦ by
              dsimp only [u_t]; split_ifs
              · linarith [(hT.subset_nonnegOrthant hu₀).1 i]
              · exact (hT.subset_nonnegOrthant hu₀).1 j)
            (hT.subset_nonnegOrthant hu₀).2
            (fun j ↦ by
              dsimp only [u_t]; by_cases hji : j = i
              · subst hji; simp [ht]
              · simp [hji])
            (fun _ ↦ le_rfl)
          have hsig : sigmaMap α u_t = sigmaMap α u₀ +
              (Real.exp (α * (u₀ i + t)) - Real.exp (α * u₀ i)) • Pi.single i (1 : ℝ) := by
            ext j; dsimp only [u_t]; by_cases hji : j = i <;> simp [hji, sigmaMap_apply]
          have h1 := hfK (sigmaMap α u_t) ⟨u_t, hu_t, rfl⟩
          rwa [hsig, map_add, map_smul, smul_eq_mul] at h1
        have hlim_neg : Tendsto (fun t : ℝ ↦ f (sigmaMap α u₀) +
            (Real.exp (α * (u₀ i + t)) - Real.exp (α * u₀ i)) * f (Pi.single i 1))
            atTop atBot :=
          tendsto_const_nhds.add_atBot (hlim.atTop_mul_const_of_neg hlt)
        obtain ⟨t, ht1, ht2⟩ := (hevent.and (hlim_neg.eventually_le_atBot γ)).exists
        linarith
      let Sx : ℝ := ∑ i, sigmaMap α x i
      have hSx_pos : 0 < Sx :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      let η : ℝ := (γ - f (sigmaMap α x)) / (2 * Sx)
      have hη_pos : 0 < η := div_pos (sub_pos.mpr hfx) (by positivity)
      refine ⟨fun i ↦ f (Pi.single i 1) + η, fun i ↦ add_pos_of_nonneg_of_pos (hc_nn i) hη_pos,
        fun u hu ↦ ?_⟩
      have hf_u : γ < f (sigmaMap α u) := hfK (sigmaMap α u) ⟨u, hu, rfl⟩
      have hu_pos : 0 < ∑ i, sigmaMap α u i :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      have hηS : η * Sx = (γ - f (sigmaMap α x)) / 2 := by
        dsimp only [η]; field_simp [hSx_pos.ne']
      have hsum_lt : ∑ i, (f (Pi.single i 1) + η) * sigmaMap α x i <
          ∑ i, (f (Pi.single i 1) + η) * sigmaMap α u i := by
        rw [sum_strongDual_add_mul_sigmaMap, sum_strongDual_add_mul_sigmaMap]
        have h1 : 0 ≤ η * ∑ i, sigmaMap α u i := mul_nonneg hη_pos.le hu_pos.le
        change f (sigmaMap α x) + η * Sx < f (sigmaMap α u) + η * ∑ i, sigmaMap α u i
        linarith
      have hsum_pos_x : 0 < ∑ i, (f (Pi.single i 1) + η) * sigmaMap α x i :=
        Finset.sum_pos (fun i _ ↦ mul_pos (add_pos_of_nonneg_of_pos (hc_nn i) hη_pos)
          (Real.exp_pos _)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      exact mul_lt_mul_of_pos_left (Real.log_lt_log hsum_pos_x hsum_lt) (one_div_pos.mpr hpos)
  obtain ⟨c, hc_pos, hsep_c⟩ := hsep
  let w₀ : Fin m → ℝ := fun i ↦ (1 / α) * Real.log (c i)
  let shift := quantizedInner α w₀ 0
  refine ⟨fun i ↦ w₀ i - shift, ?_, fun u hu ↦ ?_⟩
  · have hq := quantizedInner_add_const_left hm hα w₀ 0 (-shift)
    have hfun : (fun i ↦ w₀ i + -shift) = fun i ↦ w₀ i - shift := funext fun _ ↦ sub_eq_add_neg _ _
    rw [hfun] at hq; linarith
  · have hw₀_exp : ∀ z : Fin m → ℝ,
        ∑ i, Real.exp (α * w₀ i) * Real.exp (α * z i) = ∑ i, c i * sigmaMap α z i := fun z ↦
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [w₀, sigmaMap_apply, ← mul_assoc, mul_one_div_cancel hα, one_mul,
          Real.exp_log (hc_pos i)]
    have hq_lt : quantizedInner α w₀ x < quantizedInner α w₀ u := by
      simpa only [quantizedInner_def, hw₀_exp] using hsep_c u hu
    have hx_s := quantizedInner_add_const_left hm hα w₀ x (-shift)
    have hu_s := quantizedInner_add_const_left hm hα w₀ u (-shift)
    have hfun : (fun i ↦ w₀ i + -shift) = fun i ↦ w₀ i - shift := funext fun _ ↦ sub_eq_add_neg _ _
    rw [hfun] at hx_s hu_s; linarith

private lemma exists_weight_sep_outputCorr {m n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ≠ 0)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} [hT : IsProductionTech T]
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hconv : IsQAlphaConvex α (outputCorr T x))
    (hy_nn : y ∈ nonnegOrthant n) (hy_not : y ∉ outputCorr T x) (hne : (outputCorr T x).Nonempty) :
    ∃ p : Fin n → ℝ, quantizedInner α p 0 = 0 ∧
      ∀ v ∈ outputCorr T x, quantizedInner α p v < quantizedInner α p y := by
  classical
  let K : Set (Fin n → ℝ) := sigmaMap α '' outputCorr T x
  have hK_conv : Convex ℝ K := hconv
  have hOut_closed : IsClosed (outputCorr T x) := hT.isClosed.preimage
    (continuous_const.prodMk continuous_id)
  have hOut_compact : IsCompact (outputCorr T x) :=
    (hT.isBounded_outputCorr x).isCompact_closure.of_isClosed_subset hOut_closed subset_closure
  have hK_compact : IsCompact K := hOut_compact.image (continuous_pi fun j ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply j)))
  have hsep : ∃ c : Fin n → ℝ, (∀ j, 0 < c j) ∧
      ∀ v ∈ outputCorr T x,
        (1 / α) * Real.log (∑ j, c j * sigmaMap α v j) <
          (1 / α) * Real.log (∑ j, c j * sigmaMap α y j) := by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · let S : Set (Fin n → ℝ) := K + nonnegOrthant n
      have hS_closed : IsClosed S := (isClosed_nonnegOrthant n).add_left_of_isCompact hK_compact
      have hS_conv : Convex ℝ S := hK_conv.add (convex_nonnegOrthant n)
      have hy_not_S : sigmaMap α y ∉ S := by
        rintro ⟨_, ⟨v, hv, rfl⟩, k, hk_nn, hvk⟩
        have hle : ∀ j, y j ≤ v j := fun j ↦ by
          have h1 : sigmaMap α v j ≤ sigmaMap α y j := by
            have := congr_fun hvk j; simp only [Pi.add_apply] at this; linarith [hk_nn j]
          have h2 : α * v j ≤ α * y j := Real.exp_le_exp.mp h1
          exact (mul_le_mul_left_of_neg hneg).mp h2
        exact hy_not (hT.mono_mem hv (hT.subset_nonnegOrthant hv).1 hy_nn (fun _ ↦ le_rfl) hle)
      obtain ⟨f, γ, hfS, hfy⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hy_not_S
      have hc_nn : ∀ j, 0 ≤ -f (Pi.single j 1) := fun j ↦ by
        obtain ⟨v₀, hv₀⟩ := hne
        by_contra hlt; push Not at hlt
        have hfp : 0 < f (Pi.single j 1) := by linarith
        have hfv₀ : f (sigmaMap α v₀) < γ := hfS _
          ⟨sigmaMap α v₀, ⟨v₀, hv₀, rfl⟩, 0, fun _ ↦ le_rfl, add_zero _⟩
        let t := (γ - f (sigmaMap α v₀) + 1) / f (Pi.single j 1)
        have ht_nn : 0 ≤ t := div_nonneg (by linarith) hfp.le
        have hmemS : sigmaMap α v₀ + t • Pi.single j (1 : ℝ) ∈ S :=
          ⟨sigmaMap α v₀, ⟨v₀, hv₀, rfl⟩, t • Pi.single j (1 : ℝ), fun i ↦ by
            by_cases hij : i = j
            · simp [hij, ht_nn]
            · simp [hij], rfl⟩
        have hlt_γ := hfS _ hmemS
        rw [map_add, map_smul, smul_eq_mul] at hlt_γ
        have heq : t * f (Pi.single j 1) = γ - f (sigmaMap α v₀) + 1 := by
          dsimp only [t]; field_simp [hfp.ne']
        linarith
      let n_pos : ℝ := n
      have hn_pos : 0 < n_pos := Nat.cast_pos.mpr hn
      let η : ℝ := (f (sigmaMap α y) - γ) / (2 * n_pos)
      have hη_pos : 0 < η := div_pos (sub_pos.mpr hfy) (by positivity)
      refine ⟨fun j ↦ -f (Pi.single j 1) + η, fun j ↦ add_pos_of_nonneg_of_pos (hc_nn j) hη_pos,
        fun v hv ↦ ?_⟩
      have hy_le : ∑ j, sigmaMap α y j ≤ n_pos := by
        calc ∑ j : Fin n, sigmaMap α y j ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le (hy_nn j))
          _ = n_pos := by simp [n_pos]
      have hv_pos : 0 < ∑ j, sigmaMap α v j :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hf_v : f (sigmaMap α v) < γ := hfS _ ⟨sigmaMap α v, ⟨v, hv, rfl⟩,
        0, fun _ ↦ le_rfl, add_zero _⟩
      have hηn : η * n_pos = (f (sigmaMap α y) - γ) / 2 := by
        dsimp only [η]; field_simp [hn_pos.ne']
      have hsum_lt : ∑ j, (-f (Pi.single j 1) + η) * sigmaMap α y j <
          ∑ j, (-f (Pi.single j 1) + η) * sigmaMap α v j := by
        rw [sum_neg_strongDual_add_mul_sigmaMap, sum_neg_strongDual_add_mul_sigmaMap]
        have h1 : η * ∑ j, sigmaMap α y j ≤ η * n_pos := mul_le_mul_of_nonneg_left hy_le hη_pos.le
        have h2 : 0 ≤ η * ∑ j, sigmaMap α v j := mul_nonneg hη_pos.le hv_pos.le
        linarith
      have hsum_pos_y : 0 < ∑ j, (-f (Pi.single j 1) + η) * sigmaMap α y j :=
        Finset.sum_pos (fun j _ ↦ mul_pos (add_pos_of_nonneg_of_pos (hc_nn j) hη_pos)
          (Real.exp_pos _)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      exact mul_lt_mul_of_neg_left (Real.log_lt_log hsum_pos_y hsum_lt) (one_div_neg.mpr hneg)
    · let S : Set (Fin n → ℝ) := K - nonnegOrthant n
      have hS_closed : IsClosed S := by
        have : S = K + (-nonnegOrthant n) := sub_eq_add_neg _ _
        rw [this]; exact ((isClosed_nonnegOrthant n).neg).add_left_of_isCompact hK_compact
      have hS_conv : Convex ℝ S := hK_conv.sub (convex_nonnegOrthant n)
      have hy_not_S : sigmaMap α y ∉ S := by
        rintro ⟨_, ⟨v, hv, rfl⟩, k, hk_nn, hvk⟩
        have hle : ∀ j, y j ≤ v j := fun j ↦ by
          have h1 : sigmaMap α y j ≤ sigmaMap α v j := by
            have := congr_fun hvk j; simp only [Pi.sub_apply] at this; linarith [hk_nn j]
          exact le_of_mul_le_mul_of_pos_left (Real.exp_le_exp.mp h1) hpos
        exact hy_not (hT.mono_mem hv (hT.subset_nonnegOrthant hv).1 hy_nn (fun _ ↦ le_rfl) hle)
      obtain ⟨f, γ, hfS, hfy⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hy_not_S
      have hc_nn : ∀ j, 0 ≤ f (Pi.single j 1) := fun j ↦ by
        obtain ⟨v₀, hv₀⟩ := hne
        by_contra hlt; push Not at hlt
        have hfv₀ : f (sigmaMap α v₀) < γ := hfS _
          ⟨sigmaMap α v₀, ⟨v₀, hv₀, rfl⟩, 0, fun _ ↦ le_rfl, sub_zero _⟩
        let t := (γ - f (sigmaMap α v₀) + 1) / (-f (Pi.single j 1))
        have ht_nn : 0 ≤ t := div_nonneg (by linarith) (neg_pos.mpr hlt).le
        have hmemS : sigmaMap α v₀ - t • Pi.single j (1 : ℝ) ∈ S :=
          ⟨sigmaMap α v₀, ⟨v₀, hv₀, rfl⟩, t • Pi.single j (1 : ℝ), fun i ↦ by
            by_cases hij : i = j
            · simp [hij, ht_nn]
            · simp [hij], rfl⟩
        have hlt_γ := hfS _ hmemS
        rw [map_sub, map_smul, smul_eq_mul] at hlt_γ
        have heq : t * f (Pi.single j 1) = -(γ - f (sigmaMap α v₀) + 1) := by
          dsimp only [t]; field_simp [hlt.ne]
        linarith
      obtain ⟨B, hB⟩ := (hK_compact.isBounded).exists_norm_le
      let Bsum : ℝ := (n : ℝ) * B + 1
      have hBsum_pos : 0 < Bsum := by
        have hB_nn : 0 ≤ B := by
          obtain ⟨v₀, hv₀⟩ := hne
          exact (norm_nonneg _).trans (hB _ ⟨v₀, hv₀, rfl⟩)
        positivity
      let η : ℝ := (f (sigmaMap α y) - γ) / (2 * Bsum)
      have hη_pos : 0 < η := div_pos (sub_pos.mpr hfy) (by positivity)
      refine ⟨fun j ↦ f (Pi.single j 1) + η, fun j ↦ add_pos_of_nonneg_of_pos (hc_nn j) hη_pos,
        fun v hv ↦ ?_⟩
      have hv_sum : ∑ j, sigmaMap α v j ≤ Bsum := by
        calc ∑ j : Fin n, sigmaMap α v j ≤ ∑ _ : Fin n, B := Finset.sum_le_sum fun j _ ↦ by
              calc sigmaMap α v j ≤ |sigmaMap α v j| := le_abs_self _
                _ ≤ ‖sigmaMap α v‖ := norm_le_pi_norm (sigmaMap α v) j
                _ ≤ B := hB _ ⟨v, hv, rfl⟩
          _ = (n : ℝ) * B := by simp
          _ ≤ Bsum := le_add_of_nonneg_right zero_le_one
      have hy_pos : 0 < ∑ j, sigmaMap α y j :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hf_v : f (sigmaMap α v) < γ := hfS _ ⟨sigmaMap α v, ⟨v, hv, rfl⟩,
        0, fun _ ↦ le_rfl, sub_zero _⟩
      have hηB : η * Bsum = (f (sigmaMap α y) - γ) / 2 := by
        dsimp only [η]; field_simp [hBsum_pos.ne']
      have hsum_lt : ∑ j, (f (Pi.single j 1) + η) * sigmaMap α v j <
          ∑ j, (f (Pi.single j 1) + η) * sigmaMap α y j := by
        rw [sum_strongDual_add_mul_sigmaMap, sum_strongDual_add_mul_sigmaMap]
        have h1 : η * ∑ j, sigmaMap α v j ≤ η * Bsum := mul_le_mul_of_nonneg_left hv_sum hη_pos.le
        have h2 : 0 ≤ η * ∑ j, sigmaMap α y j := mul_nonneg hη_pos.le hy_pos.le
        linarith
      have hsum_pos_v : 0 < ∑ j, (f (Pi.single j 1) + η) * sigmaMap α v j :=
        Finset.sum_pos (fun j _ ↦ mul_pos (add_pos_of_nonneg_of_pos (hc_nn j) hη_pos)
          (Real.exp_pos _)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      exact mul_lt_mul_of_pos_left (Real.log_lt_log hsum_pos_v hsum_lt) (one_div_pos.mpr hpos)
  obtain ⟨c, hc_pos, hsep_c⟩ := hsep
  let p₀ : Fin n → ℝ := fun j ↦ (1 / α) * Real.log (c j)
  let shift := quantizedInner α p₀ 0
  refine ⟨fun j ↦ p₀ j - shift, ?_, fun v hv ↦ ?_⟩
  · have hq := quantizedInner_add_const_left hn hα p₀ 0 (-shift)
    have hfun : (fun j ↦ p₀ j + -shift) = fun j ↦ p₀ j - shift := funext fun _ ↦ sub_eq_add_neg _ _
    rw [hfun] at hq; linarith
  · have hp₀_exp : ∀ z : Fin n → ℝ,
        ∑ j, Real.exp (α * p₀ j) * Real.exp (α * z j) = ∑ j, c j * sigmaMap α z j := fun z ↦
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [p₀, sigmaMap_apply, ← mul_assoc, mul_one_div_cancel hα, one_mul,
          Real.exp_log (hc_pos j)]
    have hq_lt : quantizedInner α p₀ v < quantizedInner α p₀ y := by
      simpa only [quantizedInner_def, hp₀_exp] using hsep_c v hv
    have hv_s := quantizedInner_add_const_left hn hα p₀ v (-shift)
    have hy_s := quantizedInner_add_const_left hn hα p₀ y (-shift)
    have hfun : (fun j ↦ p₀ j + -shift) = fun j ↦ p₀ j - shift := funext fun _ ↦ sub_eq_add_neg _ _
    rw [hfun] at hv_s hy_s; linarith

/-- Input quantized cost duality for $\alpha \neq 0$: if $T \in \mathcal{T}$, $(x, y) \in T$,
$1 \le m$, and $L(y)$ is $\mathbb{Q}_\alpha$-convex, then
$\mathbb{D}_{\mathrm{in}}(x, y, T) = \inf_{w \in \mathbb{R}^m,\, \langle w, 0
\rangle_{\mathbb{Q}_\alpha} = 0} (\langle w, x \rangle_{\mathbb{Q}_\alpha} -
C_{\mathbb{Q}_\alpha}(w, y, T))$. -/
theorem transInput_eq_sInf_quantizedCost {m n : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α ≠ 0)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} [hT : IsProductionTech T]
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hconv : IsQAlphaConvex α (inputCorr T y))
    (hmem : (x, y) ∈ T) :
    transInput x y T = sInf {c : EReal | ∃ w : Fin m → ℝ, quantizedInner α w 0 = 0 ∧
      c = (quantizedInner α w x : EReal) - quantizedCost α w y T} := by
  refine le_antisymm
    (le_sInf fun _ ⟨w, _, hc⟩ ↦ hc ▸ transInput_le_sub_quantizedCost hm hα w hmem) ?_
  have hfin := transInput_attained_of_mem hm hmem
  set d₀ : ℝ := (transInput x y T).toReal
  have hd_eq : transInput x y T = (d₀ : EReal) := (EReal.coe_toReal hfin.2.1 hfin.1).symm
  rw [hd_eq]
  refine ereal_le_of_forall_le_add_eps fun ε hε ↦ ?_
  let x_eps : Fin m → ℝ := fun i ↦ x i - (d₀ + ε)
  have hx_not : x_eps ∉ inputCorr T y := fun h ↦ by
    have h1 : ((d₀ + ε : ℝ) : EReal) ≤ transInput x y T := le_transInput_of_mem h
    rw [hd_eq, EReal.coe_le_coe_iff] at h1; linarith
  obtain ⟨w, hw0, hsep⟩ := exists_weight_sep_inputCorr hm hα hconv hx_not ⟨x, hmem⟩
  have hC_ge : ((quantizedInner α w x - (d₀ + ε) : ℝ) : EReal) ≤ quantizedCost α w y T := by
    refine le_sInf ?_; rintro _ ⟨u, hu, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have h1 := (hsep u hu).le
    rwa [quantizedInner_shift_sub hm hα] at h1
  have hC_nbot : quantizedCost α w y T ≠ ⊥ := fun hb' ↦
    absurd (hb' ▸ hC_ge) (not_le_of_gt (EReal.bot_lt_coe _))
  have hC_ntop : quantizedCost α w y T ≠ ⊤ := fun ht' ↦
    absurd (ht' ▸ quantizedCost_le_of_mem α w hmem) (not_le_of_gt (EReal.coe_lt_top _))
  set c₀ : ℝ := (quantizedCost α w y T).toReal
  have hc_eq : quantizedCost α w y T = (c₀ : EReal) := (EReal.coe_toReal hC_ntop hC_nbot).symm
  rw [hc_eq, EReal.coe_le_coe_iff] at hC_ge
  have hsub : (quantizedInner α w x : EReal) - quantizedCost α w y T ≤ ((d₀ + ε : ℝ) : EReal) := by
    rw [hc_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  have hmem_s : (quantizedInner α w x : EReal) - quantizedCost α w y T ∈
      {c : EReal | ∃ w : Fin m → ℝ, quantizedInner α w 0 = 0 ∧
        c = (quantizedInner α w x : EReal) - quantizedCost α w y T} := ⟨w, hw0, rfl⟩
  exact (sInf_le hmem_s).trans hsub

/-- Output quantized revenue duality for $\alpha \neq 0$: if $T \in \mathcal{T}$, $(x, y) \in T$,
$1 \le n$, and $P(x)$ is $\mathbb{Q}_\alpha$-convex, then
$\mathbb{D}_{\mathrm{out}}(x, y, T) = \inf_{p \in \mathbb{R}^n,\, \langle p, 0
\rangle_{\mathbb{Q}_\alpha} = 0} (R_{\mathbb{Q}_\alpha}(p, x, T) - \langle p, y
\rangle_{\mathbb{Q}_\alpha})$. -/
theorem transOutput_eq_sInf_quantizedRevenue {m n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ≠ 0)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} [hT : IsProductionTech T]
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hconv : IsQAlphaConvex α (outputCorr T x))
    (hmem : (x, y) ∈ T) :
    transOutput x y T = sInf {c : EReal | ∃ p : Fin n → ℝ, quantizedInner α p 0 = 0 ∧
      c = quantizedRevenue α p x T - (quantizedInner α p y : EReal)} := by
  refine le_antisymm
    (le_sInf fun _ ⟨p, _, hc⟩ ↦ hc ▸ transOutput_le_quantizedRevenue_sub hn hα p hmem) ?_
  have hfin := transOutput_attained_of_mem hn hmem
  set d₀ : ℝ := (transOutput x y T).toReal
  have hd_eq : transOutput x y T = (d₀ : EReal) := (EReal.coe_toReal hfin.2.1 hfin.1).symm
  rw [hd_eq]
  refine ereal_le_of_forall_le_add_eps fun ε hε ↦ ?_
  have hd₀_nn : 0 ≤ d₀ := by
    have h0 := transOutput_nonneg_of_mem hmem
    rw [hd_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0; exact h0
  let y_eps : Fin n → ℝ := fun j ↦ y j + (d₀ + ε)
  have hy_nn : y_eps ∈ nonnegOrthant n := fun j ↦ by
    have := (hT.subset_nonnegOrthant hmem).2 j
    dsimp only [y_eps]; linarith
  have hy_not : y_eps ∉ outputCorr T x := fun h ↦ by
    have h1 : ((d₀ + ε : ℝ) : EReal) ≤ transOutput x y T := le_transOutput_of_mem h
    rw [hd_eq, EReal.coe_le_coe_iff] at h1; linarith
  obtain ⟨p, hp0, hsep⟩ := exists_weight_sep_outputCorr hn hα hconv hy_nn hy_not ⟨y, hmem⟩
  have hR_le : quantizedRevenue α p x T ≤ ((quantizedInner α p y + (d₀ + ε) : ℝ) : EReal) := by
    refine sSup_le ?_; rintro _ ⟨v, hv, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have h1 := (hsep v hv).le
    rw [quantizedInner_shift_add hn hα] at h1; linarith
  have hR_nbot : quantizedRevenue α p x T ≠ ⊥ := fun hb' ↦
    absurd (hb' ▸ le_quantizedRevenue_of_mem α p hmem) (not_le_of_gt (EReal.bot_lt_coe _))
  have hR_ntop : quantizedRevenue α p x T ≠ ⊤ := fun ht' ↦
    absurd (ht' ▸ hR_le) (not_le_of_gt (EReal.coe_lt_top _))
  set r₀ : ℝ := (quantizedRevenue α p x T).toReal
  have hr_eq : quantizedRevenue α p x T = (r₀ : EReal) := (EReal.coe_toReal hR_ntop hR_nbot).symm
  rw [hr_eq, EReal.coe_le_coe_iff] at hR_le
  have hsub : quantizedRevenue α p x T - (quantizedInner α p y : EReal) ≤
      ((d₀ + ε : ℝ) : EReal) := by
    rw [hr_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  have hmem_s : quantizedRevenue α p x T - (quantizedInner α p y : EReal) ∈
      {c : EReal | ∃ p : Fin n → ℝ, quantizedInner α p 0 = 0 ∧
        c = quantizedRevenue α p x T - (quantizedInner α p y : EReal)} := ⟨p, hp0, rfl⟩
  exact (sInf_le hmem_s).trans hsub

/-- Input quantized cost duality over extended weights $\mathbb{M}_\alpha = \mathbb{R} \cup
\{-\infty\}$ for $\alpha > 0$. -/
theorem transInput_eq_sInf_quantizedCostBot {m n : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} [hT : IsProductionTech T]
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hconv : IsQAlphaConvex α (inputCorr T y))
    (hmem : (x, y) ∈ T) :
    transInput x y T = sInf {c : EReal | ∃ w : Fin m → WithBot ℝ,
      quantizedInnerBot α w 0 = 0 ∧
      c = withBotToEReal (quantizedInnerBot α w x) - quantizedCostBot α w y T} := by
  refine le_antisymm
    (le_sInf fun _ ⟨w, hw0, hc⟩ ↦ hc ▸ transInput_le_sub_quantizedCostBot hα hw0
      hT.subset_nonnegOrthant hmem)
    ?_
  rw [transInput_eq_sInf_quantizedCost hm hα.ne' hconv hmem]
  refine sInf_le_sInf fun c ⟨w, hw0, hc⟩ ↦ ⟨fun i ↦ (w i : WithBot ℝ), ?_, ?_⟩
  · rw [quantizedInnerBot_coe hm, hw0]; rfl
  · rw [hc, quantizedInnerBot_coe hm, withBotToEReal_coe, quantizedCostBot_coe hm]

/-- Input quantized cost duality over extended weights $\mathbb{M}_\alpha = \mathbb{R} \cup
\{+\infty\}$ for $\alpha < 0$. -/
theorem transInput_eq_sInf_quantizedCostTop {m n : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α < 0)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} [hT : IsProductionTech T]
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hconv : IsQAlphaConvex α (inputCorr T y))
    (hmem : (x, y) ∈ T) :
    transInput x y T = sInf {c : EReal | ∃ w : Fin m → WithTop ℝ,
      quantizedInnerTop α w 0 = 0 ∧
      c = withTopToEReal (quantizedInnerTop α w x) - quantizedCostTop α w y T} := by
  refine le_antisymm
    (le_sInf fun _ ⟨w, hw0, hc⟩ ↦ hc ▸ transInput_le_sub_quantizedCostTop hα hw0
      hT.subset_nonnegOrthant hmem)
    ?_
  rw [transInput_eq_sInf_quantizedCost hm hα.ne hconv hmem]
  refine sInf_le_sInf fun c ⟨w, hw0, hc⟩ ↦ ⟨fun i ↦ (w i : WithTop ℝ), ?_, ?_⟩
  · rw [quantizedInnerTop_coe hm, hw0]; rfl
  · rw [hc, quantizedInnerTop_coe hm, withTopToEReal_coe, quantizedCostTop_coe hm]

/-- Output quantized revenue duality over extended prices $\mathbb{M}_\alpha = \mathbb{R} \cup
\{-\infty\}$ for $\alpha > 0$. -/
theorem transOutput_eq_sInf_quantizedRevenueBot {m n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} [hT : IsProductionTech T]
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hconv : IsQAlphaConvex α (outputCorr T x))
    (hmem : (x, y) ∈ T) :
    transOutput x y T = sInf {c : EReal | ∃ p : Fin n → WithBot ℝ,
      quantizedInnerBot α p 0 = 0 ∧
      c = quantizedRevenueBot α p x T - withBotToEReal (quantizedInnerBot α p y)} := by
  refine le_antisymm
    (le_sInf fun _ ⟨p, hp0, hc⟩ ↦ hc ▸ transOutput_le_quantizedRevenueBot_sub hα hp0 hmem)
    ?_
  rw [transOutput_eq_sInf_quantizedRevenue hn hα.ne' hconv hmem]
  refine sInf_le_sInf fun c ⟨p, hp0, hc⟩ ↦ ⟨fun j ↦ (p j : WithBot ℝ), ?_, ?_⟩
  · rw [quantizedInnerBot_coe hn, hp0]; rfl
  · rw [hc, quantizedInnerBot_coe hn, withBotToEReal_coe, quantizedRevenueBot_coe hn]

/-- Output quantized revenue duality over extended prices $\mathbb{M}_\alpha = \mathbb{R} \cup
\{+\infty\}$ for $\alpha < 0$. -/
theorem transOutput_eq_sInf_quantizedRevenueTop {m n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α < 0)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} [hT : IsProductionTech T]
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hconv : IsQAlphaConvex α (outputCorr T x))
    (hmem : (x, y) ∈ T) :
    transOutput x y T = sInf {c : EReal | ∃ p : Fin n → WithTop ℝ,
      quantizedInnerTop α p 0 = 0 ∧
      c = quantizedRevenueTop α p x T - withTopToEReal (quantizedInnerTop α p y)} := by
  refine le_antisymm
    (le_sInf fun _ ⟨p, hp0, hc⟩ ↦ hc ▸ transOutput_le_quantizedRevenueTop_sub hα hp0 hmem)
    ?_
  rw [transOutput_eq_sInf_quantizedRevenue hn hα.ne hconv hmem]
  refine sInf_le_sInf fun c ⟨p, hp0, hc⟩ ↦ ⟨fun j ↦ (p j : WithTop ℝ), ?_, ?_⟩
  · rw [quantizedInnerTop_coe hn, hp0]; rfl
  · rw [hc, quantizedInnerTop_coe hn, withTopToEReal_coe, quantizedRevenueTop_coe hn]

end QuantizedCostRevenueAndDuality

section ConcreteWitnesses

lemma mem_quantizedVRSTech_of_range {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (k₀ : Fin l) :
    A k₀ ∈ quantizedVRSTech α A := by
  classical
  rw [mem_quantizedVRSTech_iff]
  refine ⟨(hA k₀).1, (hA k₀).2, fun k ↦ if k = k₀ then 1 else 0,
    fun k ↦ by dsimp only; split_ifs <;> [exact zero_le_one; exact le_rfl],
    by simp, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [Real.log_exp, ← mul_assoc, inv_mul_cancel₀ hα]
  · simp [Real.log_exp, ← mul_assoc, inv_mul_cancel₀ hα]

lemma mem_quantizedCRSTech_of_range {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (k₀ : Fin l) :
    A k₀ ∈ quantizedCRSTech α A :=
  quantizedVRSTech_subset_quantizedCRSTech α A (mem_quantizedVRSTech_of_range hα hA k₀)

lemma isProductionTech_quantizedVRSTech_sampleData2D_pos :
    IsProductionTech (quantizedVRSTech 1 sampleData2D) :=
  isProductionTech_quantizedVRSTech one_ne_zero sampleData2D

lemma isProductionTech_quantizedVRSTech_sampleData2D_neg :
    IsProductionTech (quantizedVRSTech (-1) sampleData2D) :=
  isProductionTech_quantizedVRSTech (by norm_num) sampleData2D

lemma isProductionTech_quantizedCRSTech_sampleData2D_pos :
    IsProductionTech (quantizedCRSTech 1 sampleData2D) :=
  isProductionTech_quantizedCRSTech one_ne_zero (le_refl 1) sampleData2D

lemma isGraphTransHomothetic_quantizedCRSTech_sampleData2D_pos :
    IsGraphTransHomothetic (quantizedCRSTech 1 sampleData2D) :=
  isGraphTransHomothetic_quantizedCRSTech one_ne_zero sampleData2D

theorem transInput_quantizedVRSTech_duality_sampleData2D_pos :
    let := isProductionTech_quantizedVRSTech_sampleData2D_pos
    transInput (![2]) (![3]) (quantizedVRSTech 1 sampleData2D) =
      sInf {c : EReal | ∃ w : Fin 1 → ℝ, quantizedInner 1 w 0 = 0 ∧
        c = (quantizedInner 1 w ![2] : EReal) -
          quantizedCost 1 w ![3] (quantizedVRSTech 1 sampleData2D)} := by
  let := isProductionTech_quantizedVRSTech_sampleData2D_pos
  exact transInput_eq_sInf_quantizedCost (le_refl 1) one_ne_zero
    (isQAlphaConvex_inputCorr_quantizedVRSTech one_ne_zero sampleData2D ![3])
    (mem_quantizedVRSTech_of_range one_ne_zero sampleData2D_nonneg 1)

theorem transInput_quantizedVRSTech_duality_sampleData2D_neg :
    let := isProductionTech_quantizedVRSTech_sampleData2D_neg
    transInput (![2]) (![3]) (quantizedVRSTech (-1) sampleData2D) =
      sInf {c : EReal | ∃ w : Fin 1 → ℝ, quantizedInner (-1) w 0 = 0 ∧
        c = (quantizedInner (-1) w ![2] : EReal) -
          quantizedCost (-1) w ![3] (quantizedVRSTech (-1) sampleData2D)} := by
  let := isProductionTech_quantizedVRSTech_sampleData2D_neg
  exact transInput_eq_sInf_quantizedCost (le_refl 1) (by norm_num)
    (isQAlphaConvex_inputCorr_quantizedVRSTech (by norm_num) sampleData2D ![3])
    (mem_quantizedVRSTech_of_range (by norm_num) sampleData2D_nonneg 1)

theorem transOutput_quantizedCRSTech_duality_sampleData2D_pos :
    let := isProductionTech_quantizedCRSTech_sampleData2D_pos
    transOutput (![2]) (![3]) (quantizedCRSTech 1 sampleData2D) =
      sInf {c : EReal | ∃ p : Fin 1 → ℝ, quantizedInner 1 p 0 = 0 ∧
        c = quantizedRevenue 1 p ![2] (quantizedCRSTech 1 sampleData2D) -
          (quantizedInner 1 p ![3] : EReal)} := by
  let := isProductionTech_quantizedCRSTech_sampleData2D_pos
  exact transOutput_eq_sInf_quantizedRevenue (le_refl 1) one_ne_zero
    (isQAlphaConvex_outputCorr_quantizedCRSTech one_ne_zero sampleData2D ![2])
    (mem_quantizedCRSTech_of_range one_ne_zero sampleData2D_nonneg 1)

end ConcreteWitnesses

end Papers.arxiv_2408_08130
