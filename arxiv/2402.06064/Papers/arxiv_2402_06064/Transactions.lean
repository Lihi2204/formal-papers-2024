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

public import Papers.arxiv_2402_06064.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Automated Market Makers: Transactions, Traces, and Reachability

Formalization of AMM transactions (swap, AMM creation, liquidity deposit, and liquidity
redemption), transaction sequences `Tx`, valid initial states `validInit`, reachability
`reachable`, and Proposition 1 (`th:ammreachable`) from Sections 2–3 of
Daniele Pusceddu and Massimo Bartoletti, *Formalizing Automated Market Makers in the Lean 4
Theorem Prover* (`arXiv:2402.06064`, `main.tex`).

## Main definitions

- `SX`, `SX.constprod`: swap rate functions and the constant-product (Uniswap v2) swap rate
  function (Listing `list:swapdefs`).
- `Swap`, `Swap.y`, `Swap.apply`, `Swap.isOptimal`: valid swap transactions, their output
  amounts, state transitions, and optimality predicate (Listing `list:swapdefs`, L622–625).
- `Create`, `Deposit`, `Redeem`: AMM creation, liquidity addition, and liquidity removal
  transactions (Section 2, L374).
- `Tx`, `validInit`, `reachable`: inductively defined valid transaction traces and reachable
  blockchain states (Listing `tab:reachable`).

## Main results

- `amm_init_iff_mintsupply_pos`: Proposition 1 (`th:ammreachable`, `main.tex:527–531`): in any
  reachable blockchain state, a minted token `(τ₀, τ₁)` has strictly positive supply if and only
  if the AMM pair `(τ₀, τ₁)` is initialized.
- `mintedprice_pos_of_reachable`: Corollary (`main.tex:525`): in any reachable state, every
  initialized AMM pair has a strictly positive minted token price.
-/

public section

namespace Papers.arxiv_2402_06064

open scoped NNReal

/-! ### Swap rate functions and constant-product AMMs -/

/-- Swap rate function `SX := ℝ>0 → ℝ>0 → ℝ>0 → ℝ>0` (Listing `list:swapdefs`, L416).
Given input amount `x` and pool reserves `r₀, r₁`, `sx x r₀ r₁` is the output-per-input swap
rate. -/
abbrev SX := PosReal → PosReal → PosReal → PosReal

namespace SX

/-- Constant-product (Uniswap v2) swap rate function `r₁ / (r₀ + x)`
(`SX.constprod` in Listing `list:swapdefs`, L431). -/
noncomputable def constprod : SX := fun x r₀ r₁ ↦ r₁ / (r₀ + x)

@[simp]
theorem constprod_apply (x r₀ r₁ : PosReal) : constprod x r₀ r₁ = r₁ / (r₀ + x) := by
  rfl

/-- For the constant-product swap rate, any positive input amount leaves strictly positive output
reserves (`x * constprod x r₀ r₁ < r₁`). -/
theorem constprod_nodrain (x r₀ r₁ : PosReal) : x * constprod x r₀ r₁ < r₁ := by
  rw [← PosReal.coe_lt_coe, PosReal.coe_mul, constprod_apply, PosReal.coe_div, PosReal.coe_add]
  have hden : (0 : ℝ≥0) < (r₀ : ℝ≥0) + (x : ℝ≥0) := add_pos r₀.coe_pos x.coe_pos
  rw [mul_div_assoc', div_lt_iff₀ hden]
  have hlt : (x : ℝ≥0) < (r₀ : ℝ≥0) + (x : ℝ≥0) := lt_add_of_pos_left _ r₀.coe_pos
  calc (x : ℝ≥0) * (r₁ : ℝ≥0)
      < ((r₀ : ℝ≥0) + (x : ℝ≥0)) * (r₁ : ℝ≥0) := mul_lt_mul_of_pos_right hlt r₁.coe_pos
    _ = (r₁ : ℝ≥0) * ((r₀ : ℝ≥0) + (x : ℝ≥0)) := mul_comm _ _

end SX

/-! ### Swap transactions (`Swap`) -/

/-- Valid swap transaction (`structure Swap` in Listing `list:swapdefs`, L417–421) in state `s`
using swap rate function `sx`, where user `a` swaps `x` units of `τ₀` for `τ₁`. -/
structure Swap (sx : SX) (s : Γ) (a : A) (τ₀ τ₁ : T) (x : PosReal) where
  /-- User `a` holds at least `x` units of input token `τ₀`. -/
  enough : (x : ℝ≥0) ≤ s.atoms.get a τ₀
  /-- The AMM pair `(τ₀, τ₁)` is initialized in state `s`. -/
  exi : s.amms.init τ₀ τ₁
  /-- The swap does not drain the pool's `τ₁` reserves. -/
  nodrain : x * sx x (s.amms.r₀ τ₀ τ₁ exi) (s.amms.r₁ τ₀ τ₁ exi) < s.amms.r₁ τ₀ τ₁ exi

namespace Swap

variable {sx : SX} {s : Γ} {a : A} {τ₀ τ₁ : T} {x : PosReal}

/-- Output amount of token `τ₁` returned by the AMM (`Swap.y` in Listing `list:swapdefs`,
L423–424). -/
def y (sw : Swap sx s a τ₀ τ₁ x) : PosReal :=
  x * sx x (s.amms.r₀ τ₀ τ₁ sw.exi) (s.amms.r₁ τ₀ τ₁ sw.exi)

theorem y_eq (sw : Swap sx s a τ₀ τ₁ x) :
    sw.y = x * sx x (s.amms.r₀ τ₀ τ₁ sw.exi) (s.amms.r₁ τ₀ τ₁ sw.exi) := by
  rfl

theorem y_lt_r₁ (sw : Swap sx s a τ₀ τ₁ x) : sw.y < s.amms.r₁ τ₀ τ₁ sw.exi :=
  sw.nodrain

theorem ne_tokens (sw : Swap sx s a τ₀ τ₁ x) : τ₀ ≠ τ₁ :=
  AMMs.init_ne sw.exi

/-- State reached by executing swap transaction `sw`
(`Swap.apply` in Listing `list:swapdefs`, L426–429). -/
noncomputable def apply (sw : Swap sx s a τ₀ τ₁ x) : Γ where
  atoms := (s.atoms.sub a τ₀ x sw.enough).add a τ₁ sw.y
  mints := s.mints
  amms :=
    (s.amms.sub_r₁ τ₀ τ₁ sw.exi sw.y sw.y_lt_r₁).add_r₀ τ₀ τ₁
      ((s.amms.init_sub_r₁ τ₀ τ₁ sw.exi sw.y sw.y_lt_r₁ τ₀ τ₁).mpr sw.exi) x

@[simp]
theorem apply_mints (sw : Swap sx s a τ₀ τ₁ x) : sw.apply.mints = s.mints := by
  rfl

@[simp]
theorem apply_mintsupply (sw : Swap sx s a τ₀ τ₁ x) (u v : T) :
    sw.apply.mintsupply u v = s.mintsupply u v := by
  rw [Γ.mintsupply_eq, Γ.mintsupply_eq, sw.apply_mints]

@[simp]
theorem apply_amms_init (sw : Swap sx s a τ₀ τ₁ x) (u v : T) :
    sw.apply.amms.init u v ↔ s.amms.init u v := by
  simp only [apply, AMMs.init_add_r₀, AMMs.init_sub_r₁]

theorem apply_atoms_wallet_self (sw : Swap sx s a τ₀ τ₁ x) :
    sw.apply.atoms.wallet a =
      ((s.atoms.wallet a).sub τ₀ x
        (by rw [← S₀.get_eq_wallet_get]; exact sw.enough)).add τ₁ sw.y := by
  simp [apply]

theorem apply_amms_get (sw : Swap sx s a τ₀ τ₁ x) (u v : T) :
    sw.apply.amms.get u v =
      if u = τ₀ ∧ v = τ₁ then s.amms.get τ₀ τ₁ + (x : ℝ≥0)
      else if u = τ₁ ∧ v = τ₀ then s.amms.get τ₁ τ₀ - (sw.y : ℝ≥0)
      else s.amms.get u v := by
  change ((s.amms.sub_r₁ τ₀ τ₁ sw.exi sw.y sw.y_lt_r₁).add_r₀ τ₀ τ₁ _ x).get u v = _
  rw [AMMs.get_add_r₀]
  by_cases h1 : u = τ₀ ∧ v = τ₁
  · rcases h1 with ⟨hu, hv⟩
    simp only [hu, hv, and_self, ↓reduceIte]
    rw [AMMs.get_sub_r₁]
    simp [sw.ne_tokens]
  · simp only [h1, ↓reduceIte]
    rw [AMMs.get_sub_r₁]

theorem apply_r₀_val (sw : Swap sx s a τ₀ τ₁ x) :
    (sw.apply.amms.r₀ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) : ℝ≥0) =
      (s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) + (x : ℝ≥0) := by
  rw [AMMs.coe_r₀, AMMs.coe_r₀, sw.apply_amms_get]
  simp

theorem apply_r₁_val (sw : Swap sx s a τ₀ τ₁ x) :
    (sw.apply.amms.r₁ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) : ℝ≥0) =
      (s.amms.r₁ τ₀ τ₁ sw.exi : ℝ≥0) - (sw.y : ℝ≥0) := by
  rw [AMMs.coe_r₁, AMMs.coe_r₁, sw.apply_amms_get]
  simp [sw.ne_tokens.symm]

theorem apply_r₀_real (sw : Swap sx s a τ₀ τ₁ x) :
    ((sw.apply.amms.r₀ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) : ℝ≥0) : ℝ) =
      ((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) + ((x : ℝ≥0) : ℝ) := by
  exact_mod_cast sw.apply_r₀_val

theorem apply_r₁_real (sw : Swap sx s a τ₀ τ₁ x) :
    ((sw.apply.amms.r₁ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) : ℝ≥0) : ℝ) =
      ((s.amms.r₁ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) - ((sw.y : ℝ≥0) : ℝ) := by
  have hle : (sw.y : ℝ≥0) ≤ (s.amms.r₁ τ₀ τ₁ sw.exi : ℝ≥0) :=
    PosReal.coe_le_coe.mpr sw.y_lt_r₁.le
  rw [sw.apply_r₁_val, NNReal.coe_sub hle]

theorem apply_mintedprice_eq_of_ne (sw : Swap sx s a τ₀ τ₁ x) (o : T → PosReal) {u v : T}
    (huv : ¬((u = τ₀ ∧ v = τ₁) ∨ (u = τ₁ ∧ v = τ₀))) :
    sw.apply.mintedprice o u v = s.mintedprice o u v := by
  have h1 : ¬(u = τ₀ ∧ v = τ₁) := fun h ↦ huv (Or.inl h)
  have h2 : ¬(u = τ₁ ∧ v = τ₀) := fun h ↦ huv (Or.inr h)
  have h1' : ¬(v = τ₀ ∧ u = τ₁) := fun ⟨hv, hu⟩ ↦ h2 ⟨hu, hv⟩
  have h2' : ¬(v = τ₁ ∧ u = τ₀) := fun ⟨hv, hu⟩ ↦ h1 ⟨hu, hv⟩
  by_cases hi : s.amms.init u v
  · have hi' : sw.apply.amms.init u v := (sw.apply_amms_init u v).mpr hi
    rw [sw.apply.mintedprice_of_init o hi', s.mintedprice_of_init o hi, sw.apply_mints]
    simp only [AMMs.coe_r₀, AMMs.coe_r₁, sw.apply_amms_get, h1, h2, h1', h2', ↓reduceIte]
  · have hi' : ¬sw.apply.amms.init u v := by rwa [sw.apply_amms_init]
    rw [sw.apply.mintedprice_of_not_init o hi', s.mintedprice_of_not_init o hi]

/-- Optimality of a swap transaction (`main.tex`, L622–625): `sw` is optimal for price oracle `o`
if every other valid swap `sw'` by the same user on the same token pair with a different input
amount `x' ≠ x` yields strictly smaller gain. -/
def isOptimal (o : T → PosReal) (sw : Swap sx s a τ₀ τ₁ x) : Prop :=
  ∀ (x' : PosReal) (sw' : Swap sx s a τ₀ τ₁ x'),
    x' ≠ x → a.gain o s sw'.apply < a.gain o s sw.apply

theorem isOptimal_iff (o : T → PosReal) (sw : Swap sx s a τ₀ τ₁ x) :
    sw.isOptimal o ↔
      ∀ (x' : PosReal) (sw' : Swap sx s a τ₀ τ₁ x'),
        x' ≠ x → a.gain o s sw'.apply < a.gain o s sw.apply :=
  Iff.rfl

end Swap

/-! ### AMM creation (`Create`), liquidity deposit (`Deposit`), and redemption (`Redeem`) -/

/-- Valid AMM creation transaction (Section 2, L374; Proposition 1 proof, L540–541): user `a`
initializes a new AMM pair `(τ₀, τ₁)` with strictly positive reserves `v₀, v₁`. -/
structure Create (s : Γ) (a : A) (τ₀ τ₁ : T) (v₀ v₁ : PosReal) where
  /-- The two token types must be distinct. -/
  distinct : τ₀ ≠ τ₁
  /-- The AMM pair `(τ₀, τ₁)` is not yet initialized. -/
  notInit : ¬s.amms.init τ₀ τ₁
  /-- User `a` holds at least `v₀` units of `τ₀`. -/
  enough₀ : (v₀ : ℝ≥0) ≤ s.atoms.get a τ₀
  /-- User `a` holds at least `v₁` units of `τ₁`. -/
  enough₁ : (v₁ : ℝ≥0) ≤ s.atoms.get a τ₁

namespace Create

variable {s : Γ} {a : A} {τ₀ τ₁ : T} {v₀ v₁ : PosReal}

/-- Initial amount of minted LP tokens credited to user `a` (geometric mean `√(v₀ * v₁) > 0`,
symmetric in `v₀, v₁`). -/
noncomputable def minted (_c : Create s a τ₀ τ₁ v₀ v₁) : PosReal :=
  (v₀ * v₁).sqrt

/-- State reached by executing AMM creation transaction `c`. -/
noncomputable def apply (c : Create s a τ₀ τ₁ v₀ v₁) : Γ where
  atoms :=
    (s.atoms.sub a τ₀ v₀ c.enough₀).sub a τ₁ v₁
      (by simpa [S₀.get_sub_ne_token _ _ c.distinct.symm] using c.enough₁)
  mints := s.mints.add a τ₀ τ₁ c.distinct c.minted
  amms :=
    s.amms.setPair τ₀ τ₁ c.distinct v₀ v₁
      (iff_of_true v₀.coe_ne_zero v₁.coe_ne_zero)

theorem apply_atoms (c : Create s a τ₀ τ₁ v₀ v₁) :
    c.apply.atoms =
      (s.atoms.sub a τ₀ v₀ c.enough₀).sub a τ₁ v₁
        (by simpa [S₀.get_sub_ne_token _ _ c.distinct.symm] using c.enough₁) := by
  rfl

theorem apply_mints (c : Create s a τ₀ τ₁ v₀ v₁) :
    c.apply.mints = s.mints.add a τ₀ τ₁ c.distinct c.minted := by
  rfl

theorem apply_amms_get (c : Create s a τ₀ τ₁ v₀ v₁) (u v : T) :
    c.apply.amms.get u v =
      if u = τ₀ ∧ v = τ₁ then (v₀ : ℝ≥0)
      else if u = τ₁ ∧ v = τ₀ then (v₁ : ℝ≥0)
      else s.amms.get u v :=
  AMMs.get_setPair s.amms τ₀ τ₁ c.distinct v₀ v₁ _ u v

theorem apply_amms_init (c : Create s a τ₀ τ₁ v₀ v₁) (u v : T) :
    c.apply.amms.init u v ↔
      (u = τ₀ ∧ v = τ₁) ∨ (u = τ₁ ∧ v = τ₀) ∨ s.amms.init u v := by
  change (s.amms.setPair τ₀ τ₁ c.distinct v₀ v₁ _).init u v ↔ _
  rw [AMMs.init_setPair]
  by_cases h1 : u = τ₀ ∧ v = τ₁
  · simp [h1, v₀.coe_ne_zero]
  · by_cases h2 : u = τ₁ ∧ v = τ₀
    · rcases h2 with ⟨hu, hv⟩
      simp [hu, hv, c.distinct.symm, v₁.coe_ne_zero]
    · simp [h1, h2]

theorem apply_mintsupply (c : Create s a τ₀ τ₁ v₀ v₁) (u v : T) :
    c.apply.mintsupply u v =
      if (u = τ₀ ∧ v = τ₁) ∨ (u = τ₁ ∧ v = τ₀) then s.mintsupply u v + (c.minted : ℝ≥0)
      else s.mintsupply u v := by
  rw [Γ.mintsupply_eq, Γ.mintsupply_eq]
  exact s.mints.supply_add a τ₀ τ₁ c.distinct c.minted u v

end Create

/-- Valid liquidity deposit transaction (Section 2, L374): user `a` deposits proportional amounts
`v₀, v₁` into an existing AMM pair `(τ₀, τ₁)`. -/
structure Deposit (s : Γ) (a : A) (τ₀ τ₁ : T) (v₀ v₁ : PosReal) where
  /-- The AMM pair `(τ₀, τ₁)` is initialized in state `s`. -/
  exi : s.amms.init τ₀ τ₁
  /-- Deposit amounts are proportional to existing reserves (`v₀ / r₀ = v₁ / r₁`). -/
  prop : v₀ * s.amms.r₁ τ₀ τ₁ exi = v₁ * s.amms.r₀ τ₀ τ₁ exi
  /-- User `a` holds at least `v₀` units of `τ₀`. -/
  enough₀ : (v₀ : ℝ≥0) ≤ s.atoms.get a τ₀
  /-- User `a` holds at least `v₁` units of `τ₁`. -/
  enough₁ : (v₁ : ℝ≥0) ≤ s.atoms.get a τ₁

namespace Deposit

variable {s : Γ} {a : A} {τ₀ τ₁ : T} {v₀ v₁ : PosReal}

/-- Minted LP tokens issued to user `a` upon depositing `v₀, v₁`:
`(v₀ / r₀) * mintsupply_s(τ₀, τ₁)`. -/
noncomputable def minted (d : Deposit s a τ₀ τ₁ v₀ v₁) : ℝ≥0 :=
  ((v₀ : ℝ≥0) / (s.amms.r₀ τ₀ τ₁ d.exi : ℝ≥0)) * s.mintsupply τ₀ τ₁

/-- State reached by executing liquidity deposit transaction `d`. -/
noncomputable def apply (d : Deposit s a τ₀ τ₁ v₀ v₁) : Γ where
  atoms :=
    (s.atoms.sub a τ₀ v₀ d.enough₀).sub a τ₁ v₁
      (by simpa [S₀.get_sub_ne_token _ _ (AMMs.init_ne d.exi).symm] using d.enough₁)
  mints := s.mints.add a τ₀ τ₁ (AMMs.init_ne d.exi) d.minted
  amms :=
    s.amms.setPair τ₀ τ₁ (AMMs.init_ne d.exi)
      (s.amms.get τ₀ τ₁ + (v₀ : ℝ≥0)) (s.amms.get τ₁ τ₀ + (v₁ : ℝ≥0))
      (iff_of_true
        (ne_of_gt (add_pos_of_nonneg_of_pos zero_le v₀.coe_pos))
        (ne_of_gt (add_pos_of_nonneg_of_pos zero_le v₁.coe_pos)))

@[simp]
theorem apply_amms_init (d : Deposit s a τ₀ τ₁ v₀ v₁) (u v : T) :
    d.apply.amms.init u v ↔ s.amms.init u v := by
  change (s.amms.setPair τ₀ τ₁ (AMMs.init_ne d.exi) _ _ _).init u v ↔ _
  rw [AMMs.init_setPair]
  by_cases h1 : u = τ₀ ∧ v = τ₁
  · rcases h1 with ⟨hu, hv⟩
    have hpos : s.amms.get τ₀ τ₁ + (v₀ : ℝ≥0) ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos zero_le v₀.coe_pos)
    simp [hu, hv, hpos, d.exi]
  · by_cases h2 : u = τ₁ ∧ v = τ₀
    · rcases h2 with ⟨hu, hv⟩
      have hpos : s.amms.get τ₁ τ₀ + (v₁ : ℝ≥0) ≠ 0 :=
        ne_of_gt (add_pos_of_nonneg_of_pos zero_le v₁.coe_pos)
      simp [hu, hv, (AMMs.init_ne d.exi).symm, hpos, AMMs.init_symm d.exi]
    · simp [h1, h2]

theorem apply_mintsupply (d : Deposit s a τ₀ τ₁ v₀ v₁) (u v : T) :
    d.apply.mintsupply u v =
      if (u = τ₀ ∧ v = τ₁) ∨ (u = τ₁ ∧ v = τ₀) then s.mintsupply u v + d.minted
      else s.mintsupply u v := by
  rw [Γ.mintsupply_eq, Γ.mintsupply_eq]
  exact s.mints.supply_add a τ₀ τ₁ (AMMs.init_ne d.exi) d.minted u v

end Deposit

/-- Valid liquidity redemption transaction (Section 2, L374): user `a` burns `v` units of minted
token `(τ₀, τ₁)` to withdraw proportional shares of both reserves from an initialized AMM.
When `v` equals the entire minted supply, the AMM pool is completely emptied and uninitialized. -/
structure Redeem (s : Γ) (a : A) (τ₀ τ₁ : T) (v : PosReal) where
  /-- The AMM pair `(τ₀, τ₁)` is initialized in state `s`. -/
  exi : s.amms.init τ₀ τ₁
  /-- User `a` holds at least `v` units of minted token `(τ₀, τ₁)`. -/
  enough : (v : ℝ≥0) ≤ s.mints.get a τ₀ τ₁

namespace Redeem

variable {s : Γ} {a : A} {τ₀ τ₁ : T} {v : PosReal}

theorem le_mintsupply (r : Redeem s a τ₀ τ₁ v) : (v : ℝ≥0) ≤ s.mintsupply τ₀ τ₁ := by
  rw [Γ.mintsupply_eq]
  exact r.enough.trans (s.mints.get_le_supply a τ₀ τ₁)

theorem mintsupply_pos (r : Redeem s a τ₀ τ₁ v) : 0 < s.mintsupply τ₀ τ₁ :=
  lt_of_lt_of_le v.coe_pos r.le_mintsupply

/-- Amount of token `τ₀` withdrawn from the AMM upon redeeming `v` minted tokens. -/
noncomputable def out₀ (r : Redeem s a τ₀ τ₁ v) : ℝ≥0 :=
  ((v : ℝ≥0) / s.mintsupply τ₀ τ₁) * (s.amms.r₀ τ₀ τ₁ r.exi : ℝ≥0)

/-- Amount of token `τ₁` withdrawn from the AMM upon redeeming `v` minted tokens. -/
noncomputable def out₁ (r : Redeem s a τ₀ τ₁ v) : ℝ≥0 :=
  ((v : ℝ≥0) / s.mintsupply τ₀ τ₁) * (s.amms.r₁ τ₀ τ₁ r.exi : ℝ≥0)

private theorem sub_out_ne_zero_iff {M v' res : ℝ≥0} (hM : 0 < M) (hv : v' ≤ M) (hres : 0 < res) :
    res - (v' / M) * res ≠ 0 ↔ v' < M := by
  rw [ne_eq, tsub_eq_zero_iff_le]
  constructor
  · intro hnot
    by_contra hge
    have heq : v' = M := le_antisymm hv (not_lt.mp hge)
    subst heq
    have h1 : v' / v' = 1 := div_self hM.ne'
    exact hnot (by simp [h1])
  · intro hlt hle
    have hfrac_lt : v' / M < 1 := (div_lt_one hM).mpr hlt
    have hstrict : (v' / M) * res < res := by
      calc (v' / M) * res < 1 * res := mul_lt_mul_of_pos_right hfrac_lt hres
        _ = res := one_mul res
    exact not_lt_of_ge hle hstrict

/-- State reached by executing liquidity redemption transaction `r`. -/
noncomputable def apply (r : Redeem s a τ₀ τ₁ v) : Γ where
  atoms := (s.atoms.add a τ₀ r.out₀).add a τ₁ r.out₁
  mints := s.mints.sub a τ₀ τ₁ (AMMs.init_ne r.exi) v r.enough
  amms :=
    s.amms.setPair τ₀ τ₁ (AMMs.init_ne r.exi)
      (s.amms.get τ₀ τ₁ - r.out₀) (s.amms.get τ₁ τ₀ - r.out₁)
      (by
        have h0 := sub_out_ne_zero_iff r.mintsupply_pos r.le_mintsupply
          (s.amms.r₀ τ₀ τ₁ r.exi).coe_pos
        have h1 := sub_out_ne_zero_iff r.mintsupply_pos r.le_mintsupply
          (s.amms.r₁ τ₀ τ₁ r.exi).coe_pos
        rw [AMMs.coe_r₀] at h0
        rw [AMMs.coe_r₁] at h1
        simpa [out₀, out₁, AMMs.coe_r₀, AMMs.coe_r₁] using h0.trans h1.symm)

theorem apply_amms_init (r : Redeem s a τ₀ τ₁ v) (u v' : T) :
    r.apply.amms.init u v' ↔
      if (u = τ₀ ∧ v' = τ₁) ∨ (u = τ₁ ∧ v' = τ₀) then (v : ℝ≥0) < s.mintsupply τ₀ τ₁
      else s.amms.init u v' := by
  change (s.amms.setPair τ₀ τ₁ (AMMs.init_ne r.exi) _ _ _).init u v' ↔ _
  rw [AMMs.init_setPair]
  have h0 := sub_out_ne_zero_iff r.mintsupply_pos r.le_mintsupply (s.amms.r₀ τ₀ τ₁ r.exi).coe_pos
  have h1 := sub_out_ne_zero_iff r.mintsupply_pos r.le_mintsupply (s.amms.r₁ τ₀ τ₁ r.exi).coe_pos
  rw [AMMs.coe_r₀] at h0
  rw [AMMs.coe_r₁] at h1
  by_cases hc1 : u = τ₀ ∧ v' = τ₁
  · simp [hc1, out₀, AMMs.coe_r₀, h0]
  · by_cases hc2 : u = τ₁ ∧ v' = τ₀
    · rcases hc2 with ⟨hu, hv⟩
      simp [hu, hv, (AMMs.init_ne r.exi).symm, out₁, AMMs.coe_r₁, h1]
    · simp [hc1, hc2]

theorem apply_mintsupply (r : Redeem s a τ₀ τ₁ v) (u v' : T) :
    r.apply.mintsupply u v' =
      if (u = τ₀ ∧ v' = τ₁) ∨ (u = τ₁ ∧ v' = τ₀) then s.mintsupply u v' - (v : ℝ≥0)
      else s.mintsupply u v' := by
  rw [Γ.mintsupply_eq, Γ.mintsupply_eq]
  exact s.mints.supply_sub a τ₀ τ₁ (AMMs.init_ne r.exi) v r.enough u v'

end Redeem

/-! ### Transaction traces and reachable states -/

/-- Valid sequences of AMM transactions leading from initial state `init` to a target state
(`inductive Tx` in Listing `tab:reachable`, L503–509, with all four transaction kinds from
Section 2, L374). -/
inductive Tx (sx : SX) (init : Γ) : Γ → Type where
  /-- Empty sequence of transactions. -/
  | empty : Tx sx init init
  /-- Append an AMM creation transaction. -/
  | create {s' : Γ} {a : A} {τ₀ τ₁ : T} {v₀ v₁ : PosReal}
      (rs : Tx sx init s') (c : Create s' a τ₀ τ₁ v₀ v₁) :
      Tx sx init c.apply
  /-- Append a liquidity deposit transaction. -/
  | deposit {s' : Γ} {a : A} {τ₀ τ₁ : T} {v₀ v₁ : PosReal}
      (rs : Tx sx init s') (d : Deposit s' a τ₀ τ₁ v₀ v₁) :
      Tx sx init d.apply
  /-- Append a liquidity redemption transaction. -/
  | redeem {s' : Γ} {a : A} {τ₀ τ₁ : T} {v : PosReal}
      (rs : Tx sx init s') (r : Redeem s' a τ₀ τ₁ v) :
      Tx sx init r.apply
  /-- Append a swap transaction. -/
  | swap {s' : Γ} {a : A} {τ₀ τ₁ : T} {x : PosReal}
      (rs : Tx sx init s') (sw : Swap sx s' a τ₀ τ₁ x) :
      Tx sx init sw.apply

/-- Valid initial blockchain state: no initialized AMMs and no minted tokens in circulation
(`validInit` in Listing `tab:reachable`, L511–512). -/
def validInit (s : Γ) : Prop :=
  s.amms = AMMs.empty ∧ s.mints = S₁.empty

theorem validInit_iff (s : Γ) : validInit s ↔ s.amms = AMMs.empty ∧ s.mints = S₁.empty :=
  Iff.rfl

/-- A blockchain state `s` is reachable under swap rate function `sx` if it can be reached by a
valid transaction sequence from some valid initial state (`reachable` in Listing `tab:reachable`,
L514–515). -/
def reachable (sx : SX) (s : Γ) : Prop :=
  ∃ (init : Γ), Nonempty (Tx sx init s) ∧ validInit init

theorem reachable_iff (sx : SX) (s : Γ) :
    reachable sx s ↔ ∃ (init : Γ), Nonempty (Tx sx init s) ∧ validInit init :=
  Iff.rfl

/-! ### Proposition 1 (`th:ammreachable`): Existence of AMMs vs. minted token supply -/

/-- Inductive step helper on a transaction trace `tx : Tx sx init s'` starting from a valid
initial state `init`. -/
private theorem tx_amm_init_iff_mintsupply_pos {sx : SX} {init s' : Γ}
    (tx : Tx sx init s') (hinit : validInit init) (τ₀ τ₁ : T) :
    0 < s'.mintsupply τ₀ τ₁ ↔ s'.amms.init τ₀ τ₁ := by
  induction tx with
  | empty =>
    rcases hinit with ⟨hamms, hmints⟩
    rw [Γ.mintsupply_eq, hamms, hmints]
    simp
  | @create s'' _ t0 t1 _ _ _ c ih =>
    rw [c.apply_mintsupply, c.apply_amms_init]
    by_cases hc : (τ₀ = t0 ∧ τ₁ = t1) ∨ (τ₀ = t1 ∧ τ₁ = t0)
    · simp only [hc, ↓reduceIte]
      have hpos : 0 < s''.mintsupply τ₀ τ₁ + (c.minted : ℝ≥0) :=
        add_pos_of_nonneg_of_pos zero_le c.minted.coe_pos
      rcases hc with h1 | h2
      · exact iff_of_true hpos (Or.inl h1)
      · exact iff_of_true hpos (Or.inr (Or.inl h2))
    · simp only [hc, ↓reduceIte]
      have h1 : ¬(τ₀ = t0 ∧ τ₁ = t1) := fun h ↦ hc (Or.inl h)
      have h2 : ¬(τ₀ = t1 ∧ τ₁ = t0) := fun h ↦ hc (Or.inr h)
      simp only [h1, h2, false_or]
      exact ih
  | @deposit s'' _ t0 t1 _ _ _ d ih =>
    rw [d.apply_mintsupply, d.apply_amms_init]
    by_cases hc : (τ₀ = t0 ∧ τ₁ = t1) ∨ (τ₀ = t1 ∧ τ₁ = t0)
    · simp only [hc, ↓reduceIte]
      have hinit_uv : s''.amms.init τ₀ τ₁ := by
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact d.exi
        · exact AMMs.init_symm d.exi
      have hsup_pos : 0 < s''.mintsupply τ₀ τ₁ := ih.mpr hinit_uv
      exact iff_of_true (add_pos_of_pos_of_nonneg hsup_pos zero_le) hinit_uv
    · simp only [hc, ↓reduceIte]
      exact ih
  | @redeem s'' _ t0 t1 _ _ r ih =>
    rw [r.apply_mintsupply, r.apply_amms_init]
    by_cases hc : (τ₀ = t0 ∧ τ₁ = t1) ∨ (τ₀ = t1 ∧ τ₁ = t0)
    · simp only [hc, ↓reduceIte]
      have hsame : s''.mintsupply τ₀ τ₁ = s''.mintsupply t0 t1 := by
        rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1]
        · rw [h0, h1]; exact Γ.mintsupply_comm s'' t1 t0
      rw [hsame, tsub_pos_iff_lt]
    · simp only [hc, ↓reduceIte]
      exact ih
  | swap _ sw ih =>
    rw [sw.apply_mintsupply, sw.apply_amms_init]
    exact ih

/-- **Proposition 1** (Existence of AMMs *vs.* minted token supply, `th:ammreachable`,
`main.tex:527–531`): in any reachable blockchain state `s'`, for every token pair `(τ₀, τ₁)`,
the minted token supply `s'.mintsupply τ₀ τ₁` is strictly positive if and only if the AMM pair
`(τ₀, τ₁)` is initialized in `s'`. -/
theorem amm_init_iff_mintsupply_pos {sx : SX} {s' : Γ}
    (hreach : reachable sx s') (τ₀ τ₁ : T) :
    0 < s'.mintsupply τ₀ τ₁ ↔ s'.amms.init τ₀ τ₁ := by
  rcases hreach with ⟨init, ⟨tx⟩, hinit⟩
  exact tx_amm_init_iff_mintsupply_pos tx hinit τ₀ τ₁

/-- Corollary (`main.tex:525`): in any reachable blockchain state `s`, every initialized AMM pair
`(τ₀, τ₁)` has strictly positive minted token price `s.mintedprice o τ₀ τ₁` under any price
oracle `o`. -/
theorem mintedprice_pos_of_reachable {sx : SX} {s : Γ} (hreach : reachable sx s)
    (o : T → PosReal) {τ₀ τ₁ : T} (h : s.amms.init τ₀ τ₁) :
    0 < s.mintedprice o τ₀ τ₁ := by
  rw [s.mintedprice_of_init o h]
  have hsup : 0 < s.mints.supply τ₀ τ₁ := by
    rw [← Γ.mintsupply_eq]
    exact (amm_init_iff_mintsupply_pos hreach τ₀ τ₁).mpr h
  have hnum :
      0 < (s.amms.r₀ τ₀ τ₁ h : ℝ≥0) * (o τ₀ : ℝ≥0) +
        (s.amms.r₁ τ₀ τ₁ h : ℝ≥0) * (o τ₁ : ℝ≥0) :=
    add_pos (mul_pos (s.amms.r₀ τ₀ τ₁ h).coe_pos (o τ₀).coe_pos)
      (mul_pos (s.amms.r₁ τ₀ τ₁ h).coe_pos (o τ₁).coe_pos)
  exact div_pos hnum hsup

end Papers.arxiv_2402_06064
