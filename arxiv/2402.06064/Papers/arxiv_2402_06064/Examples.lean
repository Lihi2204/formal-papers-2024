module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Pusceddu, Massimo Bartoletti,
   "Formalizing Automated Market Makers in the Lean 4 Theorem Prover", arXiv:2402.06064,
   https://arxiv.org/abs/2402.06064. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06064.Arbitrage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Paper Examples, Joint Non-Vacuity, and Formalization-Note Witnesses

Formalization of the three worked examples in Section 3 (`ex:results:swapdirection`,
`ex:results:suffopt`, and the arbitrage example at `main.tex:675–686`) of
Daniele Pusceddu and Massimo Bartoletti, *Formalizing Automated Market Makers in the Lean 4
Theorem Prover* (`arXiv:2402.06064`, `main.tex`), together with:

- `exampleState_reachable`: reachability of the concrete pool state (`r₀ = 18`, `r₁ = 6`) from a
  valid initial state.
- `example_swap_sell_6_tok1_gain`, `example_swap_sell_6_tok0_gain`: Example 1
  (`ex:results:swapdirection`, `main.tex:609–620`), verifying gains `3 > 0` and `-12 < 0`.
- `example_optimal_swap_isOptimal`, `example_optimal_swap_gain`,
  `example_optimal_swap_aligned_rate`: Examples 2–3 (`ex:results:suffopt` and `main.tex:675–686`),
  verifying optimal input `x = 3`, output `y = 6`, gain `6`, and post-swap alignment `3 / 4`.
- `suffopt_literal_counterexample`: concrete reachable counterexample showing that the literal
  statement of Theorem 6 (`th:suffopt`, `main.tex:631–640`) without excluding a sole liquidity
  provider fails (`0 < 0` is false when the trader owns 100% of the pool's minted tokens).
- `headline_nonvacuity`: unconditional joint-hypothesis non-vacuity witness on a concrete
  reachable state covering all main theorems.
-/

public section

namespace Papers.arxiv_2402_06064

open scoped NNReal

/-! ### Concrete users, tokens, positive numbers, and oracle for Section 3 examples -/

/-- Trader user `a` in Examples 1–3 (holds no minted tokens). -/
def exampleTrader : A := ⟨0⟩

/-- Liquidity provider `lp` who initializes the `(τ₀, τ₁)` AMM pool. -/
def exampleLP : A := ⟨1⟩

/-- Atomic token `τ₀` in Examples 1–3 (`o(τ₀) = 3`, initial reserve `18`). -/
def exampleTok₀ : T := ⟨0⟩

/-- Atomic token `τ₁` in Examples 1–3 (`o(τ₁) = 4`, initial reserve `6`). -/
def exampleTok₁ : T := ⟨1⟩

private theorem exampleTrader_ne_lp : exampleTrader ≠ exampleLP := by
  intro h
  have hn := congrArg A.n h
  change (0 : ℕ) = 1 at hn
  omega

private theorem exampleTok₀_ne_tok₁ : exampleTok₀ ≠ exampleTok₁ := by
  intro h
  have hn := congrArg T.n h
  change (0 : ℕ) = 1 at hn
  omega

/-- Helper constructor for natural-number `PosReal` constants (`n > 0`). -/
noncomputable def posNat (n : ℕ) (hn : 0 < n) : PosReal :=
  PosReal.ofReal (n : ℝ) (Nat.cast_pos.mpr hn)

theorem coe_posNat_real (n : ℕ) (hn : 0 < n) :
    ((posNat n hn : ℝ≥0) : ℝ) = (n : ℝ) :=
  PosReal.coe_ofReal (n : ℝ) (Nat.cast_pos.mpr hn)

@[simp]
theorem coe_posNat_nnreal (n : ℕ) (hn : 0 < n) :
    (posNat n hn : ℝ≥0) = (n : ℝ≥0) := by
  apply NNReal.eq
  simp [coe_posNat_real]

/-- Price oracle from Examples 1–3 (`main.tex:615`): `o(τ₀) = 3`, `o(τ₁) = 4`, `1` elsewhere. -/
noncomputable def exampleOracle (τ : T) : PosReal :=
  if τ = exampleTok₀ then posNat 3 (by decide)
  else if τ = exampleTok₁ then posNat 4 (by decide)
  else 1

@[simp]
theorem exampleOracle_tok₀ :
    ((exampleOracle exampleTok₀ : ℝ≥0) : ℝ) = 3 := by
  simp [exampleOracle]

@[simp]
theorem exampleOracle_tok₁ :
    ((exampleOracle exampleTok₁ : ℝ≥0) : ℝ) = 4 := by
  simp [exampleOracle, exampleTok₀_ne_tok₁.symm]

/-! ### Reachable blockchain state for Examples 1–3 -/

/-- Valid initial state before pool creation: no AMMs or minted tokens; `lp` holds `18` units of
`τ₀` and `16` units of `τ₁` (retaining `10` units of `τ₁` after seeding the pool), while `trader`
holds `10` units of each token. -/
noncomputable def exampleInitState : Γ where
  atoms :=
    (((S₀.empty.add exampleLP exampleTok₀ 18).add exampleLP exampleTok₁ 16).add
      exampleTrader exampleTok₀ 10).add exampleTrader exampleTok₁ 10
  mints := S₁.empty
  amms := AMMs.empty

theorem exampleInitState_valid : validInit exampleInitState := by
  rw [validInit_iff]
  exact ⟨rfl, rfl⟩

/-- AMM creation transaction seeding pool `(τ₀, τ₁)` with reserves `r₀ = 18` and `r₁ = 6`. -/
theorem exampleCreate :
    Create exampleInitState exampleLP exampleTok₀ exampleTok₁
      (posNat 18 (by decide)) (posNat 6 (by decide)) :=
  { distinct := exampleTok₀_ne_tok₁
    notInit := AMMs.not_init_empty _ _
    enough₀ := by
      simp [exampleInitState, exampleTrader_ne_lp.symm, exampleTok₀_ne_tok₁]
    enough₁ := by
      simp only [exampleInitState, coe_posNat_nnreal]
      rw [S₀.get_add_ne_user _ exampleTrader_ne_lp.symm,
        S₀.get_add_ne_user _ exampleTrader_ne_lp.symm,
        S₀.get_add_self,
        S₀.get_add_ne_token _ _ exampleTok₀_ne_tok₁.symm,
        S₀.get_empty, zero_add]
      norm_num }

/-- Concrete reachable state `s` of Examples 1–3 (`r₀ = 18`, `r₁ = 6`). -/
noncomputable def exampleState : Γ := exampleCreate.apply

/-- `exampleState` is reachable under `SX.constprod` from `exampleInitState`. -/
theorem exampleState_reachable : reachable SX.constprod exampleState := by
  rw [reachable_iff]
  exact ⟨exampleInitState, ⟨Tx.create Tx.empty exampleCreate⟩, exampleInitState_valid⟩

theorem exampleState_init : exampleState.amms.init exampleTok₀ exampleTok₁ := by
  rw [exampleState, exampleCreate.apply_amms_init]
  exact Or.inl ⟨rfl, rfl⟩

theorem exampleState_init_symm : exampleState.amms.init exampleTok₁ exampleTok₀ :=
  AMMs.init_symm exampleState_init

theorem exampleState_r₀ :
    ((exampleState.amms.r₀ exampleTok₀ exampleTok₁ exampleState_init : ℝ≥0) : ℝ) = 18 := by
  rw [AMMs.coe_r₀, exampleState, exampleCreate.apply_amms_get]
  simp

theorem exampleState_r₁ :
    ((exampleState.amms.r₁ exampleTok₀ exampleTok₁ exampleState_init : ℝ≥0) : ℝ) = 6 := by
  rw [AMMs.coe_r₁, exampleState, exampleCreate.apply_amms_get]
  simp [exampleTok₀_ne_tok₁.symm]

theorem exampleState_r₀_symm :
    ((exampleState.amms.r₀ exampleTok₁ exampleTok₀ exampleState_init_symm : ℝ≥0) : ℝ) = 6 := by
  rw [AMMs.r₀_swap]
  exact exampleState_r₁

theorem exampleState_r₁_symm :
    ((exampleState.amms.r₁ exampleTok₁ exampleTok₀ exampleState_init_symm : ℝ≥0) : ℝ) = 18 := by
  rw [AMMs.r₁_swap]
  exact exampleState_r₀

theorem exampleState_trader_mints :
    exampleState.mints.get exampleTrader exampleTok₀ exampleTok₁ = 0 := by
  rw [exampleState, S₁.get_eq_wallet_get, exampleCreate.apply_mints,
    S₁.wallet_add_ne _ exampleTrader_ne_lp]
  simp [exampleInitState]

theorem exampleState_trader_mints_symm :
    exampleState.mints.get exampleTrader exampleTok₁ exampleTok₀ = 0 := by
  rw [exampleState.mints.get_comm]
  exact exampleState_trader_mints

theorem exampleState_trader_atoms₀ :
    exampleState.atoms.get exampleTrader exampleTok₀ = 10 := by
  rw [exampleState, exampleCreate.apply_atoms,
    S₀.get_sub_ne_user _ exampleTrader_ne_lp,
    S₀.get_sub_ne_user _ exampleTrader_ne_lp]
  simp [exampleInitState, exampleTrader_ne_lp, exampleTok₀_ne_tok₁]

theorem exampleState_trader_atoms₁ :
    exampleState.atoms.get exampleTrader exampleTok₁ = 10 := by
  rw [exampleState, exampleCreate.apply_atoms,
    S₀.get_sub_ne_user _ exampleTrader_ne_lp,
    S₀.get_sub_ne_user _ exampleTrader_ne_lp]
  simp [exampleInitState, exampleTrader_ne_lp, exampleTok₀_ne_tok₁.symm]

theorem exampleState_lp_atoms₁ :
    exampleState.atoms.get exampleLP exampleTok₁ = 10 := by
  rw [exampleState, exampleCreate.apply_atoms, S₀.get_sub_self,
    S₀.get_sub_ne_token _ _ exampleTok₀_ne_tok₁.symm]
  simp only [exampleInitState, S₀.get_add_ne_user _ exampleTrader_ne_lp.symm,
    S₀.get_add_self, S₀.get_add_ne_token _ _ exampleTok₀_ne_tok₁.symm,
    S₀.get_empty, zero_add, coe_posNat_nnreal]
  apply NNReal.eq
  norm_num

theorem exampleState_lp_owns_all_mints :
    exampleState.mints.get exampleLP exampleTok₁ exampleTok₀ =
      exampleState.mintsupply exampleTok₁ exampleTok₀ := by
  rw [exampleState.mints.get_comm, exampleState.mintsupply_comm,
    exampleState, S₁.get_eq_wallet_get, exampleCreate.apply_mints,
    exampleCreate.apply_mintsupply, S₁.wallet_add_self, W₁.get_add]
  simp [exampleInitState, Γ.mintsupply_eq]

/-! ### Example 1 (`ex:results:swapdirection`, `main.tex:609–620`) -/

/-- Swap of `6` units of `τ₁` for `τ₀` by `trader` in Example 1 (`main.tex:617`). -/
theorem exampleSwapSell6Tok₁ :
    Swap SX.constprod exampleState exampleTrader exampleTok₁ exampleTok₀
      (posNat 6 (by decide)) :=
  { enough := by
      rw [exampleState_trader_atoms₁, coe_posNat_nnreal]
      norm_num
    exi := exampleState_init_symm
    nodrain := SX.constprod_nodrain _ _ _ }

/-- Swap of `6` units of `τ₀` for `τ₁` by `trader` in Example 1 (`main.tex:618`). -/
theorem exampleSwapSell6Tok₀ :
    Swap SX.constprod exampleState exampleTrader exampleTok₀ exampleTok₁
      (posNat 6 (by decide)) :=
  { enough := by
      rw [exampleState_trader_atoms₀, coe_posNat_nnreal]
      norm_num
    exi := exampleState_init
    nodrain := SX.constprod_nodrain _ _ _ }

/-- Example 1 (`ex:results:swapdirection`, `main.tex:617`): selling `6` units of `τ₁` yields
`9` units of `τ₀`. -/
theorem example_swap_sell_6_tok1_output :
    ((exampleSwapSell6Tok₁.y : ℝ≥0) : ℝ) = 9 := by
  rw [Swap.y_eq, SX.constprod_apply]
  push_cast
  rw [coe_posNat_real, exampleState_r₀_symm, exampleState_r₁_symm]
  norm_num

/-- Example 1 (`ex:results:swapdirection`, `main.tex:617`): selling `6` units of `τ₁` gives
gain `9 · 3 - 6 · 4 = 3 > 0`. -/
theorem example_swap_sell_6_tok1_gain :
    exampleTrader.gain exampleOracle exampleState exampleSwapSell6Tok₁.apply = 3 := by
  rw [swap_gain, exampleState_trader_mints_symm, example_swap_sell_6_tok1_output]
  simp only [NNReal.coe_zero, zero_div, sub_zero, mul_one, exampleOracle_tok₀, exampleOracle_tok₁,
    coe_posNat_real]
  norm_num

/-- Example 1 (`ex:results:swapdirection`, `main.tex:618`): selling `6` units of `τ₀` yields
`3 / 2` units of `τ₁`. -/
theorem example_swap_sell_6_tok0_output :
    ((exampleSwapSell6Tok₀.y : ℝ≥0) : ℝ) = 3 / 2 := by
  rw [Swap.y_eq, SX.constprod_apply]
  push_cast
  rw [coe_posNat_real, exampleState_r₀, exampleState_r₁]
  norm_num

/-- Example 1 (`ex:results:swapdirection`, `main.tex:618`): selling `6` units of `τ₀` gives
negative gain `(3 / 2) · 4 - 6 · 3 = -12 < 0`, consistent with Lemma 5 (`swap_unique_direction`). -/
theorem example_swap_sell_6_tok0_gain :
    exampleTrader.gain exampleOracle exampleState exampleSwapSell6Tok₀.apply = -12 := by
  rw [swap_gain, exampleState_trader_mints, example_swap_sell_6_tok0_output]
  simp only [NNReal.coe_zero, zero_div, sub_zero, mul_one, exampleOracle_tok₀, exampleOracle_tok₁,
    coe_posNat_real]
  norm_num

/-! ### Examples 2–3 (`ex:results:suffopt`, `main.tex:645–653` & `main.tex:675–686`) -/

/-- Example 2 (`ex:results:suffopt`, `main.tex:647–648`): oracle exchange rate
`o(τ₀) / o(τ₁) = 3 / 4` strictly exceeds the initial AMM ratio `r₁ / r₀ = 6 / 18 = 1 / 3`. -/
theorem example_initial_rates :
    ((exampleOracle exampleTok₀ : ℝ≥0) : ℝ) / ((exampleOracle exampleTok₁ : ℝ≥0) : ℝ) = 3 / 4 ∧
    ((exampleState.amms.r₁ exampleTok₀ exampleTok₁ exampleState_init : ℝ≥0) : ℝ) /
      ((exampleState.amms.r₀ exampleTok₀ exampleTok₁ exampleState_init : ℝ≥0) : ℝ) = 1 / 3 := by
  rw [exampleOracle_tok₀, exampleOracle_tok₁, exampleState_r₀, exampleState_r₁]
  norm_num

/-- Optimal swap of `3` units of `τ₁` for `τ₀` in Example 3 (`main.tex:675–686`). -/
theorem exampleOptimalSwap :
    Swap SX.constprod exampleState exampleTrader exampleTok₁ exampleTok₀
      (posNat 3 (by decide)) :=
  { enough := by
      rw [exampleState_trader_atoms₁, coe_posNat_nnreal]
      norm_num
    exi := exampleState_init_symm
    nodrain := SX.constprod_nodrain _ _ _ }

/-- Example 3 (`main.tex:680`): the arbitrage formula evaluates to `√(3 · 6 · 18 / 4) - 6 = 3`. -/
theorem example_optimal_input_formula :
    ((posNat 3 (by decide) : ℝ≥0) : ℝ) =
      Real.sqrt (((exampleOracle exampleTok₀ : ℝ≥0) : ℝ) *
        ((exampleState.amms.r₀ exampleTok₁ exampleTok₀ exampleState_init_symm : ℝ≥0) : ℝ) *
        ((exampleState.amms.r₁ exampleTok₁ exampleTok₀ exampleState_init_symm : ℝ≥0) : ℝ) /
        ((exampleOracle exampleTok₁ : ℝ≥0) : ℝ)) -
      ((exampleState.amms.r₀ exampleTok₁ exampleTok₀ exampleState_init_symm : ℝ≥0) : ℝ) := by
  rw [coe_posNat_real, exampleOracle_tok₀, exampleOracle_tok₁,
    exampleState_r₀_symm, exampleState_r₁_symm]
  have hsq : Real.sqrt (3 * 6 * 18 / 4 : ℝ) = 9 := by
    have h81 : (3 * 6 * 18 / 4 : ℝ) = 9 ^ 2 := by norm_num
    rw [h81, Real.sqrt_sq (by norm_num)]
  linarith

/-- Example 3 (`main.tex:684`): the optimal swap outputs `y = 3 · 18 / (6 + 3) = 6` of `τ₀`. -/
theorem example_optimal_swap_output :
    ((exampleOptimalSwap.y : ℝ≥0) : ℝ) = 6 := by
  rw [Swap.y_eq, SX.constprod_apply]
  push_cast
  rw [coe_posNat_real, exampleState_r₀_symm, exampleState_r₁_symm]
  norm_num

/-- Example 3 (`main.tex:684`): the optimal swap achieves gain `6 · 3 - 3 · 4 = 6`. -/
theorem example_optimal_swap_gain :
    exampleTrader.gain exampleOracle exampleState exampleOptimalSwap.apply = 6 := by
  rw [swap_gain, exampleState_trader_mints_symm, example_optimal_swap_output]
  simp only [NNReal.coe_zero, zero_div, sub_zero, mul_one, exampleOracle_tok₀, exampleOracle_tok₁,
    coe_posNat_real]
  norm_num

/-- Example 3 (`main.tex:684`): optimality of `exampleOptimalSwap` follows directly from
Theorem 7 (`arbitrage_constprod`). -/
theorem example_optimal_swap_isOptimal :
    exampleOptimalSwap.isOptimal exampleOracle :=
  arbitrage_constprod exampleOptimalSwap exampleOracle exampleState_trader_mints_symm
    example_optimal_input_formula

/-- Example 3 (`main.tex:685`): after the optimal swap, the AMM reserve ratio aligns with the
oracle exchange rate `o(τ₀) / o(τ₁) = 3 / 4` (equivalently `r₀' / r₁' = 4 / 3`). -/
theorem example_optimal_swap_aligned_rate :
    exampleOptimalSwap.apply.amms.r₁ exampleTok₁ exampleTok₀
        ((exampleOptimalSwap.apply_amms_init _ _).mpr exampleOptimalSwap.exi) /
      exampleOptimalSwap.apply.amms.r₀ exampleTok₁ exampleTok₀
        ((exampleOptimalSwap.apply_amms_init _ _).mpr exampleOptimalSwap.exi) =
    exampleOracle exampleTok₁ / exampleOracle exampleTok₀ := by
  apply PosReal.coe_inj.mp
  apply NNReal.eq
  rw [constprod_ratio_after_real exampleOptimalSwap, PosReal.coe_div]
  push_cast
  rw [coe_posNat_real, exampleOracle_tok₀, exampleOracle_tok₁,
    exampleState_r₀_symm, exampleState_r₁_symm]
  norm_num

/-! ### Reachable counterexample to literal Theorem 6 (`th:suffopt`) without LP exclusion -/

/-- Swap of `3` units of `τ₁` by the sole liquidity provider `lp` in `exampleState`. -/
theorem exampleLPAlignedSwap :
    Swap SX.constprod exampleState exampleLP exampleTok₁ exampleTok₀
      (posNat 3 (by decide)) :=
  { enough := by
      rw [exampleState_lp_atoms₁, coe_posNat_nnreal]
      norm_num
    exi := exampleState_init_symm
    nodrain := SX.constprod_nodrain _ _ _ }

/-- Competing swap of `6` units of `τ₁` by the sole liquidity provider `lp` in `exampleState`. -/
theorem exampleLPCompetingSwap :
    Swap SX.constprod exampleState exampleLP exampleTok₁ exampleTok₀
      (posNat 6 (by decide)) :=
  { enough := by
      rw [exampleState_lp_atoms₁, coe_posNat_nnreal]
      norm_num
    exi := exampleState_init_symm
    nodrain := SX.constprod_nodrain _ _ _ }

/-- **Counterexample to the literal statement of Theorem 6 (`th:suffopt`, `main.tex:631–640`)**:
in the reachable state `exampleState`, the sole liquidity provider `lp` executes an
oracle-aligned swap `sw` (`r₁' / r₀' = o(τ₁) / o(τ₀)`), satisfying every stated hypothesis of
Theorem 6 in `main.tex:631–640`, yet `sw` is *not* strictly optimal because every swap by a sole
LP yields gain `0`. This shows the non-sole-LP hypothesis in `suffopt` is sharp. -/
theorem suffopt_literal_counterexample :
    ∃ (s : Γ) (a : A) (τ₀ τ₁ : T) (x : PosReal) (sw : Swap SX.constprod s a τ₀ τ₁ x)
      (o : T → PosReal),
      reachable SX.constprod s ∧
      sw.apply.amms.r₁ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) /
        sw.apply.amms.r₀ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) = o τ₀ / o τ₁ ∧
      ¬sw.isOptimal o := by
  refine ⟨exampleState, exampleLP, exampleTok₁, exampleTok₀, posNat 3 (by decide),
    exampleLPAlignedSwap, exampleOracle, exampleState_reachable, ?_, ?_⟩
  · apply PosReal.coe_inj.mp
    apply NNReal.eq
    rw [constprod_ratio_after_real exampleLPAlignedSwap, PosReal.coe_div]
    push_cast
    rw [coe_posNat_real, exampleOracle_tok₀, exampleOracle_tok₁,
      exampleState_r₀_symm, exampleState_r₁_symm]
    norm_num
  · intro hopt
    rw [Swap.isOptimal_iff] at hopt
    have hne : posNat 6 (by decide) ≠ posNat 3 (by decide) := by
      intro heq
      have hreal := congrArg (fun p : PosReal ↦ ((p : ℝ≥0) : ℝ)) heq
      simp only [coe_posNat_real] at hreal
      norm_num at hreal
    have hlt := hopt (posNat 6 (by decide)) exampleLPCompetingSwap hne
    have hsup_pos : 0 < exampleState.mintsupply exampleTok₁ exampleTok₀ :=
      (amm_init_iff_mintsupply_pos exampleState_reachable _ _).mpr exampleState_init_symm
    have hsup_ne : (exampleState.mintsupply exampleTok₁ exampleTok₀ : ℝ) ≠ 0 := by
      exact_mod_cast hsup_pos.ne'
    have hg1 : exampleLP.gain exampleOracle exampleState exampleLPAlignedSwap.apply = 0 := by
      rw [swap_gain, exampleState_lp_owns_all_mints, div_self hsup_ne, sub_self, mul_zero]
    have hg2 : exampleLP.gain exampleOracle exampleState exampleLPCompetingSwap.apply = 0 := by
      rw [swap_gain, exampleState_lp_owns_all_mints, div_self hsup_ne, sub_self, mul_zero]
    rw [hg1, hg2] at hlt
    exact lt_irrefl 0 hlt

/-! ### Joint non-vacuity witness for all headline theorems -/

/-- Unconditional non-degenerate joint-hypothesis witness: on the concrete reachable state
`exampleState` with distinct tokens `τ₀ ≠ τ₁`, distinct users `trader ≠ lp`, positive reserves
`(18, 6)`, and oracle `(3, 4)`, the pool has strictly positive minted supply and minted price,
the trader's optimal arbitrage swap `x = 3` yields strictly positive gain `6`, is strictly
optimal, and opposite-direction swaps yield negative gain `-12`. -/
theorem headline_nonvacuity :
    ∃ (s : Γ) (a : A) (τ₀ τ₁ : T) (x x' : PosReal)
      (sw : Swap SX.constprod s a τ₀ τ₁ x) (sw' : Swap SX.constprod s a τ₁ τ₀ x')
      (o : T → PosReal),
      reachable SX.constprod s ∧
      0 < s.mintsupply τ₀ τ₁ ∧
      0 < s.mintedprice o τ₀ τ₁ ∧
      s.mints.get a τ₀ τ₁ = 0 ∧
      sw.isOptimal o ∧
      0 < a.gain o s sw.apply ∧
      a.gain o s sw'.apply < 0 := by
  refine ⟨exampleState, exampleTrader, exampleTok₁, exampleTok₀,
    posNat 3 (by decide), posNat 6 (by decide),
    exampleOptimalSwap, exampleSwapSell6Tok₀, exampleOracle,
    exampleState_reachable,
    (amm_init_iff_mintsupply_pos exampleState_reachable _ _).mpr exampleState_init_symm,
    mintedprice_pos_of_reachable exampleState_reachable exampleOracle exampleState_init_symm,
    exampleState_trader_mints_symm,
    example_optimal_swap_isOptimal,
    by rw [example_optimal_swap_gain]; norm_num,
    by rw [example_swap_sell_6_tok0_gain]; norm_num⟩

end Papers.arxiv_2402_06064
