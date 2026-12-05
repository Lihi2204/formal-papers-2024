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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Automated Market Makers: Core State, Supply, Price, Networth, and Gain

Core definitions for the Automated Market Maker (AMM) model from Section 2 of
Daniele Pusceddu and Massimo Bartoletti, *Formalizing Automated Market Makers in the Lean 4
Theorem Prover* (`arXiv:2402.06064`, `main.tex`).

## Main definitions

- `PosReal`: strictly positive real numbers (`ℝ>0`), represented as nonnegative reals with a
  strict positivity witness, supporting addition, multiplication, division, square root, and a
  linear order.
- `A`, `T`: user identifiers and atomic token types.
- `W₀`, `S₀`: atomic token wallets (`T →₀ ℝ≥0`) and user atomic-wallet maps (`A →₀ W₀`).
- `W₁`, `S₁`: minted token wallets (symmetric irreflexive `T →₀ W₀`) and user minted-wallet maps
  (`A →₀ W₁`).
- `AMMs`, `Γ`: AMM reserve tables (irreflexive pools whose reserves are simultaneously zero or
  strictly positive) and full blockchain states.
- `S₀.supply`, `S₁.supply`, `AMMs.supply`, `Γ.atomsupply`, `Γ.mintsupply`: token supplies
  (Listing `list:supplydefs`).
- `AMMs.init`, `AMMs.r₀`, `AMMs.r₁`: AMM initialization predicate and positive reserve accessors
  (Listing `list:ammapi`).
- `W₀.value`, `W₁.value`, `Γ.mintedprice`, `Γ.networth`, `A.gain`: wallet values, minted-token
  prices, user networth, and gain across state transitions (Listing `list:networth`).
-/

public section

namespace Papers.arxiv_2402_06064

open scoped NNReal

/-! ### Helper lemma for finitely supported sums -/

/-- Split a `Finsupp.sum` into the contribution at a single coordinate `a` and the sum over the
erased support. -/
theorem finsupp_sum_eq_add_erase {α M N : Type*} [Zero M] [AddCommMonoid N]
    (g : α →₀ M) (a : α) (f : α → M → N) (hf0 : f a 0 = 0) :
    g.sum f = f a (g a) + (g.erase a).sum f := by
  classical
  simp only [Finsupp.sum, Finsupp.support_erase]
  have hcongr :
      ∑ x ∈ g.support.erase a, f x ((g.erase a) x) = ∑ x ∈ g.support.erase a, f x (g x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hx)]
  rw [hcongr]
  by_cases ha : a ∈ g.support
  · exact (Finset.add_sum_erase g.support (fun x ↦ f x (g x)) ha).symm
  · have hg0 : g a = 0 := Finsupp.notMem_support_iff.mp ha
    rw [hg0, hf0, zero_add, Finset.erase_eq_of_notMem ha]

/-! ### Strictly positive real numbers -/

/-- Strictly positive real numbers (`ℝ>0` in `main.tex`), represented as a nonnegative real number
together with a proof that it is strictly positive. -/
@[ext]
structure PosReal where
  /-- The underlying nonnegative real value. -/
  val : ℝ≥0
  /-- Witness that the value is strictly positive. -/
  pos : 0 < val

namespace PosReal

/-- Coercion from `PosReal` to `ℝ≥0`. -/
@[coe]
def toNNReal (x : PosReal) : ℝ≥0 := x.val

instance : Coe PosReal ℝ≥0 := ⟨toNNReal⟩

/-- Underlying real number of a `PosReal`. -/
def toReal (x : PosReal) : ℝ := (x.val : ℝ)

@[simp]
theorem val_eq_coe (x : PosReal) : x.val = (x : ℝ≥0) := by
  rfl

@[simp]
theorem toReal_eq_coe (x : PosReal) : x.toReal = ((x : ℝ≥0) : ℝ) := by
  rfl

@[simp]
theorem coe_mk (v : ℝ≥0) (hv : 0 < v) : ((⟨v, hv⟩ : PosReal) : ℝ≥0) = v := by
  rfl

theorem coe_pos (x : PosReal) : (0 : ℝ≥0) < (x : ℝ≥0) := x.pos

theorem coe_ne_zero (x : PosReal) : (x : ℝ≥0) ≠ 0 := ne_of_gt x.pos

theorem real_pos (x : PosReal) : (0 : ℝ) < ((x : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr x.pos

theorem real_ne_zero (x : PosReal) : ((x : ℝ≥0) : ℝ) ≠ 0 := ne_of_gt x.real_pos

theorem coe_injective : Function.Injective (fun x : PosReal ↦ (x : ℝ≥0)) :=
  fun _ _ h ↦ PosReal.ext h

@[simp, norm_cast]
theorem coe_inj {x y : PosReal} : (x : ℝ≥0) = (y : ℝ≥0) ↔ x = y :=
  coe_injective.eq_iff

/-- Addition of strictly positive reals. -/
instance : Add PosReal where
  add x y := ⟨x.val + y.val, add_pos x.pos y.pos⟩

/-- Multiplication of strictly positive reals. -/
instance : Mul PosReal where
  mul x y := ⟨x.val * y.val, mul_pos x.pos y.pos⟩

/-- Division of strictly positive reals. -/
noncomputable instance : Div PosReal where
  div x y := ⟨x.val / y.val, div_pos x.pos y.pos⟩

/-- Multiplicative unit `1 : PosReal`. -/
instance : One PosReal where
  one := ⟨1, one_pos⟩

instance : Inhabited PosReal := ⟨1⟩

/-- Linear order on `PosReal` lifted from `ℝ≥0`. -/
noncomputable instance : LinearOrder PosReal where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := PosReal.ext (le_antisymm h₁ h₂)
  le_total _ _ := le_total _ _
  toDecidableLE x y := inferInstanceAs (Decidable (x.val ≤ y.val))
  toDecidableLT x y := inferInstanceAs (Decidable (x.val < y.val))
  toDecidableEq x y := decidable_of_iff (x.val = y.val) PosReal.ext_iff.symm

@[simp, norm_cast]
theorem coe_one : ((1 : PosReal) : ℝ≥0) = 1 := by
  rfl

@[simp, norm_cast]
theorem coe_add (x y : PosReal) : ((x + y : PosReal) : ℝ≥0) = (x : ℝ≥0) + (y : ℝ≥0) := by
  rfl

@[simp, norm_cast]
theorem coe_mul (x y : PosReal) : ((x * y : PosReal) : ℝ≥0) = (x : ℝ≥0) * (y : ℝ≥0) := by
  rfl

@[simp, norm_cast]
theorem coe_div (x y : PosReal) : ((x / y : PosReal) : ℝ≥0) = (x : ℝ≥0) / (y : ℝ≥0) := by
  rfl

@[simp, norm_cast]
theorem coe_le_coe {x y : PosReal} : (x : ℝ≥0) ≤ (y : ℝ≥0) ↔ x ≤ y := by
  rfl

@[simp, norm_cast]
theorem coe_lt_coe {x y : PosReal} : (x : ℝ≥0) < (y : ℝ≥0) ↔ x < y := by
  rfl

/-- Construct a `PosReal` from a positive `ℝ`. -/
noncomputable def ofReal (r : ℝ) (hr : 0 < r) : PosReal :=
  ⟨⟨r, hr.le⟩, NNReal.coe_pos.mp hr⟩

@[simp]
theorem coe_ofReal (r : ℝ) (hr : 0 < r) : ((ofReal r hr : PosReal) : ℝ) = r := by
  rfl

/-- Square root on `PosReal`. -/
noncomputable def sqrt (x : PosReal) : PosReal :=
  ⟨NNReal.sqrt x.val, NNReal.sqrt_pos.mpr x.pos⟩

@[simp]
theorem coe_sqrt (x : PosReal) : ((x.sqrt : PosReal) : ℝ≥0) = NNReal.sqrt x.val := by
  rfl

theorem real_sqrt (x : PosReal) : ((x.sqrt : PosReal) : ℝ) = Real.sqrt ((x : ℝ≥0) : ℝ) := by
  rw [coe_sqrt]
  refine (Real.sqrt_eq_iff_eq_sq (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mpr ?_ |>.symm
  exact_mod_cast (NNReal.sq_sqrt x.val).symm

end PosReal

/-! ### Users and atomic token types -/

/-- Universe of blockchain users (`structure A` in Listing `tab:amm-system`). -/
@[ext]
structure A where
  /-- Numeric user identifier. -/
  n : ℕ
deriving DecidableEq

/-- Universe of atomic token types (`structure T` in Listing `tab:amm-system`). -/
@[ext]
structure T where
  /-- Numeric token identifier. -/
  n : ℕ
deriving DecidableEq

/-! ### Atomic token wallets (`W₀`) and atomic state (`S₀`) -/

/-- Wallet of atomic tokens (`structure W₀` in Listing `tab:amm-system`). -/
@[ext]
structure W₀ where
  /-- Finitely supported map from atomic tokens to nonnegative balances. -/
  bal : T →₀ ℝ≥0

namespace W₀

/-- The empty atomic wallet. -/
def empty : W₀ := ⟨0⟩

instance : Zero W₀ := ⟨empty⟩

instance : Inhabited W₀ := ⟨0⟩

@[simp]
theorem bal_zero : (0 : W₀).bal = 0 := by
  rfl

@[simp]
theorem bal_empty : empty.bal = 0 := by
  rfl

theorem empty_eq_zero : empty = 0 := by
  rfl

/-- Balance of atomic token `τ` in wallet `w`. -/
def get (w : W₀) (τ : T) : ℝ≥0 := w.bal τ

@[simp]
theorem get_zero (τ : T) : (0 : W₀).get τ = 0 := by
  rfl

@[simp]
theorem get_empty (τ : T) : empty.get τ = 0 := by
  rfl

theorem get_eq_bal (w : W₀) (τ : T) : w.get τ = w.bal τ := by
  rfl

/-- Add `x` units of atomic token `τ` to wallet `w`. -/
noncomputable def add (w : W₀) (τ : T) (x : ℝ≥0) : W₀ :=
  ⟨by classical exact w.bal.update τ (w.bal τ + x)⟩

/-- Subtract `x` units of atomic token `τ` from wallet `w`, given sufficient balance. -/
noncomputable def sub (w : W₀) (τ : T) (x : ℝ≥0) (_h : x ≤ w.get τ) : W₀ :=
  ⟨by classical exact w.bal.update τ (w.bal τ - x)⟩

/-- Set the balance of atomic token `τ` to zero (`drain₀` in `main.tex`, L548). -/
noncomputable def drain (w : W₀) (τ : T) : W₀ :=
  ⟨w.bal.erase τ⟩

theorem bal_drain (w : W₀) (τ : T) : (w.drain τ).bal = w.bal.erase τ := by
  rfl

@[simp]
theorem get_add_self (w : W₀) (τ : T) (x : ℝ≥0) : (w.add τ x).get τ = w.get τ + x := by
  classical
  simp [add, get]

@[simp]
theorem get_add_ne (w : W₀) {τ τ' : T} (h : τ' ≠ τ) (x : ℝ≥0) :
    (w.add τ x).get τ' = w.get τ' := by
  classical
  simp [add, get, h]

theorem get_add (w : W₀) (τ τ' : T) (x : ℝ≥0) :
    (w.add τ x).get τ' = if τ' = τ then w.get τ + x else w.get τ' := by
  classical
  simp [add, get, Function.update_apply]

@[simp]
theorem get_sub_self (w : W₀) (τ : T) (x : ℝ≥0) (h : x ≤ w.get τ) :
    (w.sub τ x h).get τ = w.get τ - x := by
  classical
  simp [sub, get]

@[simp]
theorem get_sub_ne (w : W₀) {τ τ' : T} (hne : τ' ≠ τ) (x : ℝ≥0) (h : x ≤ w.get τ) :
    (w.sub τ x h).get τ' = w.get τ' := by
  classical
  simp [sub, get, hne]

theorem get_sub (w : W₀) (τ τ' : T) (x : ℝ≥0) (h : x ≤ w.get τ) :
    (w.sub τ x h).get τ' = if τ' = τ then w.get τ - x else w.get τ' := by
  classical
  simp [sub, get, Function.update_apply]

@[simp]
theorem get_drain_self (w : W₀) (τ : T) : (w.drain τ).get τ = 0 := by
  simp [drain, get]

@[simp]
theorem get_drain_ne (w : W₀) {τ τ' : T} (h : τ' ≠ τ) : (w.drain τ).get τ' = w.get τ' := by
  simp [drain, get, Finsupp.erase_ne h]

theorem drain_add (w : W₀) (τ : T) (x : ℝ≥0) : (w.add τ x).drain τ = w.drain τ := by
  apply W₀.ext
  apply Finsupp.ext
  intro τ'
  change ((w.add τ x).drain τ).get τ' = (w.drain τ).get τ'
  by_cases h : τ' = τ
  · subst h; simp
  · simp [h]

theorem drain_sub (w : W₀) (τ : T) (x : ℝ≥0) (hx : x ≤ w.get τ) :
    (w.sub τ x hx).drain τ = w.drain τ := by
  apply W₀.ext
  apply Finsupp.ext
  intro τ'
  change ((w.sub τ x hx).drain τ).get τ' = (w.drain τ).get τ'
  by_cases h : τ' = τ
  · subst h; simp
  · simp [h]

/-- Value of an atomic wallet `w` under atomic price oracle `o : T → PosReal`
(`W₀.value` in Listing `list:networth`). -/
noncomputable def value (w : W₀) (o : T → PosReal) : ℝ≥0 :=
  w.bal.sum fun τ x ↦ x * (o τ : ℝ≥0)

theorem value_eq_sum (w : W₀) (o : T → PosReal) :
    w.value o = w.bal.sum fun τ x ↦ x * (o τ : ℝ≥0) := by
  rfl

@[simp]
theorem value_zero (o : T → PosReal) : (0 : W₀).value o = 0 := by
  simp [value]

end W₀

/-- Map from users to their atomic token wallets (`structure S₀` in Listing `tab:amm-system`). -/
@[ext]
structure S₀ where
  /-- Finitely supported map from users to atomic wallets. -/
  map : A →₀ W₀

namespace S₀

/-- Empty atomic state where every user has an empty atomic wallet. -/
def empty : S₀ := ⟨0⟩

instance : Inhabited S₀ := ⟨empty⟩

/-- Atomic wallet of user `a` in state `s`. -/
def wallet (s : S₀) (a : A) : W₀ := s.map a

/-- Atomic balance of token `τ` owned by user `a` in state `s`. -/
def get (s : S₀) (a : A) (τ : T) : ℝ≥0 := (s.map a).get τ

theorem get_eq_wallet_get (s : S₀) (a : A) (τ : T) : s.get a τ = (s.wallet a).get τ := by
  rfl

@[simp]
theorem wallet_empty (a : A) : empty.wallet a = 0 := by
  rfl

@[simp]
theorem get_empty (a : A) (τ : T) : empty.get a τ = 0 := by
  rfl

/-- Credit `x` units of atomic token `τ` to user `a`. -/
noncomputable def add (s : S₀) (a : A) (τ : T) (x : ℝ≥0) : S₀ :=
  ⟨by classical exact s.map.update a ((s.map a).add τ x)⟩

/-- Debit `x` units of atomic token `τ` from user `a`, given sufficient balance. -/
noncomputable def sub (s : S₀) (a : A) (τ : T) (x : ℝ≥0) (h : x ≤ s.get a τ) : S₀ :=
  ⟨by classical exact s.map.update a ((s.map a).sub τ x h)⟩

@[simp]
theorem wallet_add_self (s : S₀) (a : A) (τ : T) (x : ℝ≥0) :
    (s.add a τ x).wallet a = (s.wallet a).add τ x := by
  classical
  simp [add, wallet]

@[simp]
theorem wallet_add_ne (s : S₀) {a b : A} (h : b ≠ a) (τ : T) (x : ℝ≥0) :
    (s.add a τ x).wallet b = s.wallet b := by
  classical
  simp [add, wallet, h]

@[simp]
theorem wallet_sub_self (s : S₀) (a : A) (τ : T) (x : ℝ≥0) (hx : x ≤ s.get a τ) :
    (s.sub a τ x hx).wallet a = (s.wallet a).sub τ x (by rwa [← get_eq_wallet_get]) := by
  classical
  simp [sub, wallet]

@[simp]
theorem wallet_sub_ne (s : S₀) {a b : A} (h : b ≠ a) (τ : T) (x : ℝ≥0) (hx : x ≤ s.get a τ) :
    (s.sub a τ x hx).wallet b = s.wallet b := by
  classical
  simp [sub, wallet, h]

@[simp]
theorem get_add_self (s : S₀) (a : A) (τ : T) (x : ℝ≥0) :
    (s.add a τ x).get a τ = s.get a τ + x := by
  rw [get_eq_wallet_get, wallet_add_self, W₀.get_add_self, ← get_eq_wallet_get]

@[simp]
theorem get_add_ne_token (s : S₀) (a : A) {τ τ' : T} (h : τ' ≠ τ) (x : ℝ≥0) :
    (s.add a τ x).get a τ' = s.get a τ' := by
  rw [get_eq_wallet_get, wallet_add_self, W₀.get_add_ne _ h, ← get_eq_wallet_get]

@[simp]
theorem get_add_ne_user (s : S₀) {a b : A} (h : b ≠ a) (τ τ' : T) (x : ℝ≥0) :
    (s.add a τ x).get b τ' = s.get b τ' := by
  rw [get_eq_wallet_get, wallet_add_ne s h, ← get_eq_wallet_get]

@[simp]
theorem get_sub_self (s : S₀) (a : A) (τ : T) (x : ℝ≥0) (hx : x ≤ s.get a τ) :
    (s.sub a τ x hx).get a τ = s.get a τ - x := by
  rw [get_eq_wallet_get, wallet_sub_self, W₀.get_sub_self, ← get_eq_wallet_get]

@[simp]
theorem get_sub_ne_token (s : S₀) (a : A) {τ τ' : T} (h : τ' ≠ τ) (x : ℝ≥0) (hx : x ≤ s.get a τ) :
    (s.sub a τ x hx).get a τ' = s.get a τ' := by
  rw [get_eq_wallet_get, wallet_sub_self, W₀.get_sub_ne _ h, ← get_eq_wallet_get]

@[simp]
theorem get_sub_ne_user (s : S₀) {a b : A} (h : b ≠ a) (τ τ' : T) (x : ℝ≥0) (hx : x ≤ s.get a τ) :
    (s.sub a τ x hx).get b τ' = s.get b τ' := by
  rw [get_eq_wallet_get, wallet_sub_ne s h, ← get_eq_wallet_get]

/-- Total supply of atomic token `τ` across all user wallets
(`S₀.supply` in Listing `list:supplydefs`). -/
noncomputable def supply (s : S₀) (τ : T) : ℝ≥0 :=
  s.map.sum fun _ w ↦ w.get τ

@[simp]
theorem supply_empty (τ : T) : empty.supply τ = 0 := by
  simp [supply, empty]

end S₀

/-! ### Minted token wallets (`W₁`) and minted state (`S₁`) -/

/-- Wallet of minted LP tokens (`structure W₁` in Listing `tab:amm-system`).
Minted token types are unordered pairs of distinct atomic tokens `(τ₀, τ₁)`. -/
@[ext]
structure W₁ where
  /-- Curried balance map `τ₀ ↦ τ₁ ↦ amount`. -/
  bal : T →₀ W₀
  /-- Symmetry: the pair `(τ₀, τ₁)` denotes the same minted token as `(τ₁, τ₀)`. -/
  unord : ∀ τ₀ τ₁ : T, (bal τ₀).get τ₁ = (bal τ₁).get τ₀
  /-- Irreflexivity: there is no minted token for a pair `(τ, τ)`. -/
  distinct : ∀ τ : T, (bal τ).get τ = 0

namespace W₁

/-- Empty minted wallet. -/
def empty : W₁ where
  bal := 0
  unord _ _ := rfl
  distinct _ := rfl

instance : Zero W₁ := ⟨empty⟩

instance : Inhabited W₁ := ⟨0⟩

@[simp]
theorem bal_zero : (0 : W₁).bal = 0 := by
  rfl

/-- Balance of minted token `(τ₀, τ₁)` in wallet `w`. -/
def get (w : W₁) (τ₀ τ₁ : T) : ℝ≥0 := (w.bal τ₀).get τ₁

@[simp]
theorem get_zero (τ₀ τ₁ : T) : (0 : W₁).get τ₀ τ₁ = 0 := by
  rfl

@[simp]
theorem get_empty (τ₀ τ₁ : T) : empty.get τ₀ τ₁ = 0 := by
  rfl

theorem get_comm (w : W₁) (τ₀ τ₁ : T) : w.get τ₀ τ₁ = w.get τ₁ τ₀ :=
  w.unord τ₀ τ₁

@[simp]
theorem get_self (w : W₁) (τ : T) : w.get τ τ = 0 :=
  w.distinct τ

/-- Uncurried finitely supported map `w.u : T × T →₀ ℝ≥0` (`w.u` in `main.tex`, L444). -/
noncomputable def u (w : W₁) : T × T →₀ ℝ≥0 :=
  (w.bal.mapRange W₀.bal W₀.bal_zero).uncurry

@[simp]
theorem u_apply (w : W₁) (p : T × T) : w.u p = w.get p.1 p.2 := by
  rw [u, Finsupp.uncurry_apply, Finsupp.mapRange_apply]
  rfl

@[simp]
theorem u_zero : (0 : W₁).u = 0 := by
  ext p
  simp

/-- Value of a minted wallet `w` under a minted-token price function `o : T → T → ℝ≥0`
(`W₁.value` in Listing `list:networth`). -/
noncomputable def value (w : W₁) (o : T → T → ℝ≥0) : ℝ≥0 :=
  (w.u.sum fun p x ↦ x * o p.1 p.2) / 2

theorem value_eq_sum (w : W₁) (o : T → T → ℝ≥0) :
    w.value o = (w.u.sum fun p x ↦ x * o p.1 p.2) / 2 := by
  rfl

@[simp]
theorem value_zero (o : T → T → ℝ≥0) : (0 : W₁).value o = 0 := by
  simp [value]

/-- Update both symmetric entries `(τ₀, τ₁)` and `(τ₁, τ₀)` in a curried `T →₀ W₀` map. -/
private noncomputable def setPairBal (f : T →₀ W₀) (τ₀ τ₁ : T) (v : ℝ≥0) : T →₀ W₀ := by
  classical
  exact
    let f₁ := f.update τ₀ ⟨(f τ₀).bal.update τ₁ v⟩
    f₁.update τ₁ ⟨(f₁ τ₁).bal.update τ₀ v⟩

private theorem setPairBal_apply {f : T →₀ W₀} {τ₀ τ₁ a b : T} (hne : τ₀ ≠ τ₁) (v : ℝ≥0) :
    ((setPairBal f τ₀ τ₁ v) a).get b =
      if (a = τ₀ ∧ b = τ₁) ∨ (a = τ₁ ∧ b = τ₀) then v else (f a).get b := by
  classical
  simp only [setPairBal, W₀.get, Finsupp.coe_update, Function.update_apply]
  by_cases ha1 : a = τ₁
  · subst ha1
    simp only [↓reduceIte]
    by_cases hb0 : b = τ₀
    · subst hb0; simp
    · simp [hb0, hne.symm]
  · simp only [ha1, ↓reduceIte]
    by_cases ha0 : a = τ₀
    · subst ha0
      simp only [↓reduceIte]
      by_cases hb1 : b = τ₁
      · subst hb1; simp
      · simp [hb1]
    · simp [ha0]

/-- Zero out minted token `(τ₀, τ₁)` (and symmetrically `(τ₁, τ₀)`) from wallet `w`
(`drain₁` in `main.tex`, L548). -/
noncomputable def drain (w : W₁) (τ₀ τ₁ : T) : W₁ :=
  if h : τ₀ = τ₁ then w
  else
    { bal := setPairBal w.bal τ₀ τ₁ 0
      unord := fun a b ↦ by
        rw [setPairBal_apply h, setPairBal_apply h]
        have hiff : ((a = τ₀ ∧ b = τ₁) ∨ (a = τ₁ ∧ b = τ₀)) ↔
            ((b = τ₀ ∧ a = τ₁) ∨ (b = τ₁ ∧ a = τ₀)) := by tauto
        simp only [hiff]
        split_ifs
        · rfl
        · exact w.unord a b
      distinct := fun a ↦ by
        rw [setPairBal_apply h]
        have hnd : ¬((a = τ₀ ∧ a = τ₁) ∨ (a = τ₁ ∧ a = τ₀)) := by
          rintro (⟨rfl, h1⟩ | ⟨rfl, h1⟩)
          · exact h h1
          · exact h h1.symm
        simp only [hnd, ↓reduceIte]
        exact w.distinct a }

theorem get_drain (w : W₁) (τ₀ τ₁ a b : T) :
    (w.drain τ₀ τ₁).get a b =
      if (a = τ₀ ∧ b = τ₁) ∨ (a = τ₁ ∧ b = τ₀) then 0 else w.get a b := by
  by_cases h : τ₀ = τ₁
  · subst h
    simp only [drain, dite_true]
    split_ifs with hcond
    · rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact w.get_self _
    · rfl
  · simp only [drain, h, ↓reduceDIte, get]
    exact setPairBal_apply h 0

@[simp]
theorem get_drain_self (w : W₁) (τ₀ τ₁ : T) : (w.drain τ₀ τ₁).get τ₀ τ₁ = 0 := by
  simp [get_drain]

@[simp]
theorem get_drain_swap (w : W₁) (τ₀ τ₁ : T) : (w.drain τ₀ τ₁).get τ₁ τ₀ = 0 := by
  simp [get_drain]

/-- Add `x` units of minted token `(τ₀, τ₁)` to wallet `w` (for distinct `τ₀ ≠ τ₁`). -/
noncomputable def add (w : W₁) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (x : ℝ≥0) : W₁ where
  bal := setPairBal w.bal τ₀ τ₁ (w.get τ₀ τ₁ + x)
  unord a b := by
    rw [setPairBal_apply hne, setPairBal_apply hne]
    have hiff : ((a = τ₀ ∧ b = τ₁) ∨ (a = τ₁ ∧ b = τ₀)) ↔
        ((b = τ₀ ∧ a = τ₁) ∨ (b = τ₁ ∧ a = τ₀)) := by tauto
    simp only [hiff]
    split_ifs
    · rfl
    · exact w.unord a b
  distinct a := by
    rw [setPairBal_apply hne]
    have hnd : ¬((a = τ₀ ∧ a = τ₁) ∨ (a = τ₁ ∧ a = τ₀)) := by
      rintro (⟨rfl, h1⟩ | ⟨rfl, h1⟩)
      · exact hne h1
      · exact hne h1.symm
    simp only [hnd, ↓reduceIte]
    exact w.distinct a

/-- Subtract `x` units of minted token `(τ₀, τ₁)` from wallet `w`. -/
noncomputable def sub (w : W₁) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (x : ℝ≥0) (_h : x ≤ w.get τ₀ τ₁) :
    W₁ where
  bal := setPairBal w.bal τ₀ τ₁ (w.get τ₀ τ₁ - x)
  unord a b := by
    rw [setPairBal_apply hne, setPairBal_apply hne]
    have hiff : ((a = τ₀ ∧ b = τ₁) ∨ (a = τ₁ ∧ b = τ₀)) ↔
        ((b = τ₀ ∧ a = τ₁) ∨ (b = τ₁ ∧ a = τ₀)) := by tauto
    simp only [hiff]
    split_ifs
    · rfl
    · exact w.unord a b
  distinct a := by
    rw [setPairBal_apply hne]
    have hnd : ¬((a = τ₀ ∧ a = τ₁) ∨ (a = τ₁ ∧ a = τ₀)) := by
      rintro (⟨rfl, h1⟩ | ⟨rfl, h1⟩)
      · exact hne h1
      · exact hne h1.symm
    simp only [hnd, ↓reduceIte]
    exact w.distinct a

theorem get_add (w : W₁) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (x : ℝ≥0) (a b : T) :
    (w.add τ₀ τ₁ hne x).get a b =
      if (a = τ₀ ∧ b = τ₁) ∨ (a = τ₁ ∧ b = τ₀) then w.get τ₀ τ₁ + x else w.get a b :=
  setPairBal_apply hne (w.get τ₀ τ₁ + x)

theorem get_sub (w : W₁) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (x : ℝ≥0) (hx : x ≤ w.get τ₀ τ₁) (a b : T) :
    (w.sub τ₀ τ₁ hne x hx).get a b =
      if (a = τ₀ ∧ b = τ₁) ∨ (a = τ₁ ∧ b = τ₀) then w.get τ₀ τ₁ - x else w.get a b :=
  setPairBal_apply hne (w.get τ₀ τ₁ - x)

end W₁

/-- Map from users to their minted token wallets (`structure S₁` in Listing `tab:amm-system`). -/
@[ext]
structure S₁ where
  /-- Finitely supported map from users to minted wallets. -/
  map : A →₀ W₁

namespace S₁

/-- Empty minted state where no minted tokens are in circulation. -/
def empty : S₁ := ⟨0⟩

instance : Inhabited S₁ := ⟨empty⟩

/-- Minted wallet of user `a` in state `s`. -/
def wallet (s : S₁) (a : A) : W₁ := s.map a

/-- Minted balance of token pair `(τ₀, τ₁)` owned by user `a`. -/
def get (s : S₁) (a : A) (τ₀ τ₁ : T) : ℝ≥0 := (s.map a).get τ₀ τ₁

theorem get_eq_wallet_get (s : S₁) (a : A) (τ₀ τ₁ : T) :
    s.get a τ₀ τ₁ = (s.wallet a).get τ₀ τ₁ := by
  rfl

@[simp]
theorem wallet_empty (a : A) : empty.wallet a = 0 := by
  rfl

@[simp]
theorem get_empty (a : A) (τ₀ τ₁ : T) : empty.get a τ₀ τ₁ = 0 := by
  rfl

theorem get_comm (s : S₁) (a : A) (τ₀ τ₁ : T) : s.get a τ₀ τ₁ = s.get a τ₁ τ₀ :=
  (s.map a).get_comm τ₀ τ₁

/-- Credit `x` units of minted token `(τ₀, τ₁)` to user `a`. -/
noncomputable def add (s : S₁) (a : A) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (x : ℝ≥0) : S₁ :=
  ⟨by classical exact s.map.update a ((s.map a).add τ₀ τ₁ hne x)⟩

/-- Debit `x` units of minted token `(τ₀, τ₁)` from user `a`. -/
noncomputable def sub (s : S₁) (a : A) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (x : ℝ≥0)
    (hx : x ≤ s.get a τ₀ τ₁) : S₁ :=
  ⟨by classical exact s.map.update a ((s.map a).sub τ₀ τ₁ hne x hx)⟩

@[simp]
theorem wallet_add_self (s : S₁) (a : A) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (x : ℝ≥0) :
    (s.add a τ₀ τ₁ hne x).wallet a = (s.wallet a).add τ₀ τ₁ hne x := by
  classical
  simp [add, wallet]

@[simp]
theorem wallet_add_ne (s : S₁) {a b : A} (h : b ≠ a) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (x : ℝ≥0) :
    (s.add a τ₀ τ₁ hne x).wallet b = s.wallet b := by
  classical
  simp [add, wallet, h]

@[simp]
theorem wallet_sub_self (s : S₁) (a : A) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (x : ℝ≥0)
    (hx : x ≤ s.get a τ₀ τ₁) :
    (s.sub a τ₀ τ₁ hne x hx).wallet a =
      (s.wallet a).sub τ₀ τ₁ hne x (by rwa [← get_eq_wallet_get]) := by
  classical
  simp [sub, wallet]

@[simp]
theorem wallet_sub_ne (s : S₁) {a b : A} (h : b ≠ a) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (x : ℝ≥0)
    (hx : x ≤ s.get a τ₀ τ₁) :
    (s.sub a τ₀ τ₁ hne x hx).wallet b = s.wallet b := by
  classical
  simp [sub, wallet, h]

/-- Total circulating supply of minted token `(τ₀, τ₁)` across all users
(`S₁.supply` in Listing `list:supplydefs`). -/
noncomputable def supply (s : S₁) (τ₀ τ₁ : T) : ℝ≥0 :=
  s.map.sum fun _ w ↦ w.get τ₀ τ₁

@[simp]
theorem supply_empty (τ₀ τ₁ : T) : empty.supply τ₀ τ₁ = 0 := by
  simp [supply, empty]

theorem supply_comm (s : S₁) (τ₀ τ₁ : T) : s.supply τ₀ τ₁ = s.supply τ₁ τ₀ := by
  simp only [supply, Finsupp.sum]
  exact Finset.sum_congr rfl fun a _ ↦ (s.map a).get_comm τ₀ τ₁

/-- Every individual user's minted balance is bounded above by the total minted supply. -/
theorem get_le_supply (s : S₁) (a : A) (τ₀ τ₁ : T) : s.get a τ₀ τ₁ ≤ s.supply τ₀ τ₁ := by
  by_cases ha : a ∈ s.map.support
  · exact Finset.single_le_sum (f := fun b ↦ (s.map b).get τ₀ τ₁) (fun _ _ ↦ zero_le) ha
  · have h0 : s.map a = 0 := Finsupp.notMem_support_iff.mp ha
    simp [get, h0]

/-- Updating one user's minted wallet shifts supply by the difference in that user's balance. -/
private theorem supply_update_aux (s : S₁) (a : A) (w : W₁) (τ₀ τ₁ : T) :
    (⟨by classical exact s.map.update a w⟩ : S₁).supply τ₀ τ₁ + s.get a τ₀ τ₁ =
      s.supply τ₀ τ₁ + w.get τ₀ τ₁ := by
  classical
  simp only [supply, get]
  set f : A → W₁ → ℝ≥0 := fun _ v ↦ v.get τ₀ τ₁
  have hf0 : f a 0 = 0 := W₁.get_zero τ₀ τ₁
  have herase : (s.map.update a w).erase a = s.map.erase a := by
    ext b
    by_cases h : b = a
    · subst h; simp
    · simp [Finsupp.erase_ne h]
  have hupd : (s.map.update a w).sum f = f a w + (s.map.erase a).sum f := by
    rw [finsupp_sum_eq_add_erase (s.map.update a w) a f hf0, herase]
    simp
  have horig : s.map.sum f = f a (s.map a) + (s.map.erase a).sum f :=
    finsupp_sum_eq_add_erase s.map a f hf0
  rw [hupd, horig]
  change (w.get τ₀ τ₁ + (s.map.erase a).sum f) + (s.map a).get τ₀ τ₁ =
    ((s.map a).get τ₀ τ₁ + (s.map.erase a).sum f) + w.get τ₀ τ₁
  ring

theorem supply_add (s : S₁) (a : A) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (x : ℝ≥0) (u v : T) :
    (s.add a τ₀ τ₁ hne x).supply u v =
      if (u = τ₀ ∧ v = τ₁) ∨ (u = τ₁ ∧ v = τ₀) then s.supply u v + x else s.supply u v := by
  have h := s.supply_update_aux a ((s.map a).add τ₀ τ₁ hne x) u v
  change (s.add a τ₀ τ₁ hne x).supply u v + s.get a u v =
      s.supply u v + ((s.map a).add τ₀ τ₁ hne x).get u v at h
  rw [W₁.get_add] at h
  split_ifs with hc
  · simp only [hc, ↓reduceIte] at h
    have hsame : (s.map a).get τ₀ τ₁ = s.get a u v := by
      rcases hc with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]; rfl
      · rw [hu, hv]; exact s.get_comm a τ₀ τ₁
    rw [hsame] at h
    exact add_right_cancel (by rw [h]; ring)
  · simp only [hc, ↓reduceIte] at h
    exact add_right_cancel h

theorem supply_sub (s : S₁) (a : A) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (x : ℝ≥0)
    (hx : x ≤ s.get a τ₀ τ₁) (u v : T) :
    (s.sub a τ₀ τ₁ hne x hx).supply u v =
      if (u = τ₀ ∧ v = τ₁) ∨ (u = τ₁ ∧ v = τ₀) then s.supply u v - x else s.supply u v := by
  have hx' : x ≤ (s.map a).get τ₀ τ₁ := hx
  have h := s.supply_update_aux a ((s.map a).sub τ₀ τ₁ hne x hx') u v
  change (s.sub a τ₀ τ₁ hne x hx).supply u v + s.get a u v =
      s.supply u v + ((s.map a).sub τ₀ τ₁ hne x hx').get u v at h
  rw [W₁.get_sub] at h
  split_ifs with hc
  · simp only [hc, ↓reduceIte] at h
    have hsame : (s.map a).get τ₀ τ₁ = s.get a u v := by
      rcases hc with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]; rfl
      · rw [hu, hv]; exact s.get_comm a τ₀ τ₁
    have hle_get : x ≤ s.get a u v := hsame ▸ hx
    have hle_sup : x ≤ s.supply u v := hle_get.trans (s.get_le_supply a u v)
    rw [hsame] at h
    have h1 : (s.sub a τ₀ τ₁ hne x hx).supply u v + s.get a u v =
        (s.supply u v - x) + s.get a u v := by
      calc (s.sub a τ₀ τ₁ hne x hx).supply u v + s.get a u v
          = s.supply u v + (s.get a u v - x) := h
        _ = (s.supply u v - x) + x + (s.get a u v - x) := by rw [tsub_add_cancel_of_le hle_sup]
        _ = (s.supply u v - x) + ((s.get a u v - x) + x) := by ring
        _ = (s.supply u v - x) + s.get a u v := by rw [tsub_add_cancel_of_le hle_get]
    exact add_right_cancel h1
  · simp only [hc, ↓reduceIte] at h
    exact add_right_cancel h

end S₁

/-! ### AMM pools (`AMMs`) and full blockchain state (`Γ`) -/

/-- Set of AMM liquidity pools (`structure AMMs` in Listing `tab:amm-system`).
`(res τ₀).get τ₁` holds the reserve of token `τ₀` in the AMM pair `(τ₀, τ₁)`. -/
@[ext]
structure AMMs where
  /-- Curried reserve table `τ₀ ↦ τ₁ ↦ reserve of τ₀ in pair (τ₀, τ₁)`. -/
  res : T →₀ W₀
  /-- No AMM pairs a token with itself. -/
  distinct : ∀ τ : T, (res τ).get τ = 0
  /-- Either both reserves of a pair are zero (uninitialized) or both are strictly positive. -/
  posres : ∀ τ₀ τ₁ : T, (res τ₀).get τ₁ ≠ 0 ↔ (res τ₁).get τ₀ ≠ 0

namespace AMMs

/-- Empty AMM state with no initialized pools. -/
def empty : AMMs where
  res := 0
  distinct _ := rfl
  posres _ _ := Iff.rfl

instance : Inhabited AMMs := ⟨empty⟩

/-- Reserve of token `τ₀` in the AMM pair `(τ₀, τ₁)`. -/
def get (amms : AMMs) (τ₀ τ₁ : T) : ℝ≥0 := (amms.res τ₀).get τ₁

@[simp]
theorem get_empty (τ₀ τ₁ : T) : empty.get τ₀ τ₁ = 0 := by
  rfl

@[simp]
theorem get_self (amms : AMMs) (τ : T) : amms.get τ τ = 0 := amms.distinct τ

/-- Predicate asserting that the AMM pair `(τ₀, τ₁)` is initialized
(`AMMs.init` in Listing `list:ammapi`). -/
def init (amms : AMMs) (τ₀ τ₁ : T) : Prop := amms.get τ₀ τ₁ ≠ 0

theorem init_iff (amms : AMMs) (τ₀ τ₁ : T) : amms.init τ₀ τ₁ ↔ amms.get τ₀ τ₁ ≠ 0 := Iff.rfl

theorem init_symm {amms : AMMs} {τ₀ τ₁ : T} (h : amms.init τ₀ τ₁) : amms.init τ₁ τ₀ :=
  (amms.posres τ₀ τ₁).mp h

theorem init_comm (amms : AMMs) (τ₀ τ₁ : T) : amms.init τ₀ τ₁ ↔ amms.init τ₁ τ₀ :=
  amms.posres τ₀ τ₁

theorem init_ne {amms : AMMs} {τ₀ τ₁ : T} (h : amms.init τ₀ τ₁) : τ₀ ≠ τ₁ := by
  rintro rfl
  exact h (amms.distinct τ₀)

@[simp]
theorem not_init_empty (τ₀ τ₁ : T) : ¬empty.init τ₀ τ₁ := by
  simp [init, empty, get]

/-- Strictly positive reserve of `τ₀` in initialized AMM pair `(τ₀, τ₁)`
(`AMMs.r₀` in Listing `list:ammapi`). -/
def r₀ (amms : AMMs) (τ₀ τ₁ : T) (h : amms.init τ₀ τ₁) : PosReal :=
  ⟨amms.get τ₀ τ₁, pos_iff_ne_zero.mpr h⟩

/-- Strictly positive reserve of `τ₁` in initialized AMM pair `(τ₀, τ₁)`
(`AMMs.r₁` in Listing `list:ammapi`). -/
def r₁ (amms : AMMs) (τ₀ τ₁ : T) (h : amms.init τ₀ τ₁) : PosReal :=
  ⟨amms.get τ₁ τ₀, pos_iff_ne_zero.mpr (init_symm h)⟩

@[simp]
theorem coe_r₀ (amms : AMMs) (τ₀ τ₁ : T) (h : amms.init τ₀ τ₁) :
    (amms.r₀ τ₀ τ₁ h : ℝ≥0) = amms.get τ₀ τ₁ := by
  rfl

@[simp]
theorem coe_r₁ (amms : AMMs) (τ₀ τ₁ : T) (h : amms.init τ₀ τ₁) :
    (amms.r₁ τ₀ τ₁ h : ℝ≥0) = amms.get τ₁ τ₀ := by
  rfl

theorem r₀_swap (amms : AMMs) (τ₀ τ₁ : T) (h : amms.init τ₀ τ₁) :
    amms.r₀ τ₁ τ₀ (init_symm h) = amms.r₁ τ₀ τ₁ h := by
  rfl

theorem r₁_swap (amms : AMMs) (τ₀ τ₁ : T) (h : amms.init τ₀ τ₁) :
    amms.r₁ τ₁ τ₀ (init_symm h) = amms.r₀ τ₀ τ₁ h := by
  rfl

/-- Total reserve of atomic token `τ` locked across all AMM pairs
(`AMMs.supply` in Listing `list:supplydefs`). -/
noncomputable def supply (amms : AMMs) (τ : T) : ℝ≥0 :=
  (amms.res τ).bal.sum fun _ x ↦ x

@[simp]
theorem supply_empty (τ : T) : empty.supply τ = 0 := by
  simp [supply, empty]

/-- Set both reserves `(τ₀, τ₁) ↦ v₀` and `(τ₁, τ₀) ↦ v₁` in a curried `T →₀ W₀` table. -/
private noncomputable def setPairRes (f : T →₀ W₀) (τ₀ τ₁ : T) (v₀ v₁ : ℝ≥0) : T →₀ W₀ := by
  classical
  exact
    let f₁ := f.update τ₀ ⟨(f τ₀).bal.update τ₁ v₀⟩
    f₁.update τ₁ ⟨(f₁ τ₁).bal.update τ₀ v₁⟩

private theorem setPairRes_apply {f : T →₀ W₀} {τ₀ τ₁ a b : T} (hne : τ₀ ≠ τ₁) (v₀ v₁ : ℝ≥0) :
    ((setPairRes f τ₀ τ₁ v₀ v₁) a).get b =
      if a = τ₀ ∧ b = τ₁ then v₀ else if a = τ₁ ∧ b = τ₀ then v₁ else (f a).get b := by
  classical
  simp only [setPairRes, W₀.get, Finsupp.coe_update, Function.update_apply]
  by_cases ha1 : a = τ₁
  · subst ha1
    simp only [↓reduceIte, hne.symm, false_and]
    by_cases hb0 : b = τ₀
    · subst hb0; simp
    · simp [hb0]
  · simp only [ha1, ↓reduceIte, false_and]
    by_cases ha0 : a = τ₀
    · subst ha0
      simp only [↓reduceIte, true_and]
      by_cases hb1 : b = τ₁
      · subst hb1; simp
      · simp [hb1]
    · simp [ha0]

/-- Update both reserves of a distinct token pair `(τ₀, τ₁)` preserving `AMMs.posres`. -/
noncomputable def setPair (amms : AMMs) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (v₀ v₁ : ℝ≥0)
    (hpos : v₀ ≠ 0 ↔ v₁ ≠ 0) : AMMs where
  res := setPairRes amms.res τ₀ τ₁ v₀ v₁
  distinct a := by
    rw [setPairRes_apply hne]
    have h1 : ¬(a = τ₀ ∧ a = τ₁) := fun ⟨h0, h1⟩ ↦ hne (h0.symm.trans h1)
    have h2 : ¬(a = τ₁ ∧ a = τ₀) := fun ⟨h0, h1⟩ ↦ hne (h1.symm.trans h0)
    simp only [h1, h2, ↓reduceIte]
    exact amms.distinct a
  posres a b := by
    rw [setPairRes_apply hne, setPairRes_apply hne]
    by_cases h1 : a = τ₀ ∧ b = τ₁
    · rcases h1 with ⟨ha, hb⟩
      simp [ha, hb, hne.symm, hpos]
    · by_cases h2 : a = τ₁ ∧ b = τ₀
      · rcases h2 with ⟨ha, hb⟩
        simp [ha, hb, hne.symm, hpos.symm]
      · have h1' : ¬(b = τ₀ ∧ a = τ₁) := fun ⟨hb, ha⟩ ↦ h2 ⟨ha, hb⟩
        have h2' : ¬(b = τ₁ ∧ a = τ₀) := fun ⟨hb, ha⟩ ↦ h1 ⟨ha, hb⟩
        simp [h1, h2, h1', h2', amms.posres a b]

theorem get_setPair (amms : AMMs) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (v₀ v₁ : ℝ≥0)
    (hpos : v₀ ≠ 0 ↔ v₁ ≠ 0) (a b : T) :
    (amms.setPair τ₀ τ₁ hne v₀ v₁ hpos).get a b =
      if a = τ₀ ∧ b = τ₁ then v₀ else if a = τ₁ ∧ b = τ₀ then v₁ else amms.get a b :=
  setPairRes_apply hne v₀ v₁

theorem init_setPair (amms : AMMs) (τ₀ τ₁ : T) (hne : τ₀ ≠ τ₁) (v₀ v₁ : ℝ≥0)
    (hpos : v₀ ≠ 0 ↔ v₁ ≠ 0) (a b : T) :
    (amms.setPair τ₀ τ₁ hne v₀ v₁ hpos).init a b ↔
      if a = τ₀ ∧ b = τ₁ then v₀ ≠ 0 else if a = τ₁ ∧ b = τ₀ then v₁ ≠ 0 else amms.init a b := by
  simp only [init, get_setPair]
  split_ifs <;> rfl

/-- Add `x` units of `τ₀` to the `τ₀`-reserve of an initialized AMM pair `(τ₀, τ₁)`
(`AMMs.add_r₀` in Listing `list:swapdefs`). -/
noncomputable def add_r₀ (amms : AMMs) (τ₀ τ₁ : T) (h : amms.init τ₀ τ₁) (x : PosReal) : AMMs :=
  amms.setPair τ₀ τ₁ (init_ne h) (amms.get τ₀ τ₁ + x.val) (amms.get τ₁ τ₀)
    (by
      have h1 : amms.get τ₀ τ₁ + x.val ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos zero_le x.pos)
      have h2 : amms.get τ₁ τ₀ ≠ 0 := init_symm h
      exact iff_of_true h1 h2)

/-- Subtract `y` units of `τ₁` from the `τ₁`-reserve of an initialized AMM pair `(τ₀, τ₁)`,
requiring `y < r₁` so the pool is not drained (`AMMs.sub_r₁` in Listing `list:swapdefs`). -/
noncomputable def sub_r₁ (amms : AMMs) (τ₀ τ₁ : T) (h : amms.init τ₀ τ₁) (y : PosReal)
    (hy : y < amms.r₁ τ₀ τ₁ h) : AMMs :=
  amms.setPair τ₀ τ₁ (init_ne h) (amms.get τ₀ τ₁) (amms.get τ₁ τ₀ - y.val)
    (by
      have h1 : amms.get τ₀ τ₁ ≠ 0 := h
      have h2 : amms.get τ₁ τ₀ - y.val ≠ 0 := ne_of_gt (tsub_pos_of_lt hy)
      exact iff_of_true h1 h2)

@[simp]
theorem init_add_r₀ (amms : AMMs) (τ₀ τ₁ : T) (h : amms.init τ₀ τ₁) (x : PosReal) (a b : T) :
    (amms.add_r₀ τ₀ τ₁ h x).init a b ↔ amms.init a b := by
  simp only [init, add_r₀, get_setPair]
  by_cases h1 : a = τ₀ ∧ b = τ₁
  · rcases h1 with ⟨ha, hb⟩
    have hinit : amms.get τ₀ τ₁ ≠ 0 := h
    simp [ha, hb, hinit]
  · by_cases h2 : a = τ₁ ∧ b = τ₀
    · rcases h2 with ⟨ha, hb⟩
      simp [ha, hb, (init_ne h).symm]
    · simp [h1, h2]

@[simp]
theorem init_sub_r₁ (amms : AMMs) (τ₀ τ₁ : T) (h : amms.init τ₀ τ₁) (y : PosReal)
    (hy : y < amms.r₁ τ₀ τ₁ h) (a b : T) :
    (amms.sub_r₁ τ₀ τ₁ h y hy).init a b ↔ amms.init a b := by
  simp only [init, sub_r₁, get_setPair]
  by_cases h1 : a = τ₀ ∧ b = τ₁
  · rcases h1 with ⟨ha, hb⟩
    simp [ha, hb]
  · by_cases h2 : a = τ₁ ∧ b = τ₀
    · rcases h2 with ⟨ha, hb⟩
      have hsub : amms.get τ₁ τ₀ - (y : ℝ≥0) ≠ 0 := ne_of_gt (tsub_pos_of_lt hy)
      have hsymm : amms.get τ₁ τ₀ ≠ 0 := init_symm h
      simp [ha, hb, (init_ne h).symm, hsub, hsymm]
    · simp [h1, h2]

theorem get_add_r₀ (amms : AMMs) (τ₀ τ₁ : T) (h : amms.init τ₀ τ₁) (x : PosReal) (a b : T) :
    (amms.add_r₀ τ₀ τ₁ h x).get a b =
      if a = τ₀ ∧ b = τ₁ then amms.get τ₀ τ₁ + (x : ℝ≥0) else amms.get a b := by
  simp only [add_r₀, get_setPair, PosReal.val_eq_coe]
  by_cases h1 : a = τ₀ ∧ b = τ₁
  · simp [h1]
  · by_cases h2 : a = τ₁ ∧ b = τ₀
    · rcases h2 with ⟨ha, hb⟩; simp [ha, hb, (init_ne h).symm]
    · simp [h1, h2]

theorem get_sub_r₁ (amms : AMMs) (τ₀ τ₁ : T) (h : amms.init τ₀ τ₁) (y : PosReal)
    (hy : y < amms.r₁ τ₀ τ₁ h) (a b : T) :
    (amms.sub_r₁ τ₀ τ₁ h y hy).get a b =
      if a = τ₁ ∧ b = τ₀ then amms.get τ₁ τ₀ - (y : ℝ≥0) else amms.get a b := by
  simp only [sub_r₁, get_setPair, PosReal.val_eq_coe]
  by_cases h1 : a = τ₀ ∧ b = τ₁
  · rcases h1 with ⟨ha, hb⟩; simp [ha, hb, init_ne h]
  · by_cases h2 : a = τ₁ ∧ b = τ₀
    · rcases h2 with ⟨ha, hb⟩; simp [ha, hb, (init_ne h).symm]
    · simp [h1, h2]

end AMMs

/-- Blockchain state (`structure Γ` in Listing `tab:amm-system`), abstracting to user atomic
wallets, user minted wallets, and AMM pool reserves. -/
@[ext]
structure Γ where
  /-- Users' atomic token wallets. -/
  atoms : S₀
  /-- Users' minted token wallets. -/
  mints : S₁
  /-- AMM pool reserves. -/
  amms : AMMs

namespace Γ

/-- Total supply of atomic token `τ` across user wallets and AMM reserves
(`Γ.atomsupply` in Listing `list:supplydefs`). -/
noncomputable def atomsupply (s : Γ) (τ : T) : ℝ≥0 :=
  s.atoms.supply τ + s.amms.supply τ

/-- Total circulating supply of minted token `(τ₀, τ₁)`
(`Γ.mintsupply` in Listing `list:supplydefs`). -/
noncomputable def mintsupply (s : Γ) (τ₀ τ₁ : T) : ℝ≥0 :=
  s.mints.supply τ₀ τ₁

theorem mintsupply_eq (s : Γ) (τ₀ τ₁ : T) : s.mintsupply τ₀ τ₁ = s.mints.supply τ₀ τ₁ := by
  rfl

theorem mintsupply_comm (s : Γ) (τ₀ τ₁ : T) : s.mintsupply τ₀ τ₁ = s.mintsupply τ₁ τ₀ :=
  s.mints.supply_comm τ₀ τ₁

/-- Price of one unit of minted token `(τ₀, τ₁)` under atomic price oracle `o`
(`Γ.mintedprice` in Listing `list:networth`). -/
noncomputable def mintedprice (s : Γ) (o : T → PosReal) (τ₀ τ₁ : T) : ℝ≥0 := by
  classical
  exact
    if h : s.amms.init τ₀ τ₁ then
      ((s.amms.r₀ τ₀ τ₁ h : ℝ≥0) * (o τ₀ : ℝ≥0) +
        (s.amms.r₁ τ₀ τ₁ h : ℝ≥0) * (o τ₁ : ℝ≥0)) / s.mints.supply τ₀ τ₁
    else 0

theorem mintedprice_of_init (s : Γ) (o : T → PosReal) {τ₀ τ₁ : T} (h : s.amms.init τ₀ τ₁) :
    s.mintedprice o τ₀ τ₁ =
      ((s.amms.r₀ τ₀ τ₁ h : ℝ≥0) * (o τ₀ : ℝ≥0) +
        (s.amms.r₁ τ₀ τ₁ h : ℝ≥0) * (o τ₁ : ℝ≥0)) / s.mints.supply τ₀ τ₁ := by
  classical
  simp [mintedprice, h]

theorem mintedprice_of_not_init (s : Γ) (o : T → PosReal) {τ₀ τ₁ : T} (h : ¬s.amms.init τ₀ τ₁) :
    s.mintedprice o τ₀ τ₁ = 0 := by
  classical
  simp [mintedprice, h]

theorem mintedprice_comm (s : Γ) (o : T → PosReal) (τ₀ τ₁ : T) :
    s.mintedprice o τ₀ τ₁ = s.mintedprice o τ₁ τ₀ := by
  by_cases h : s.amms.init τ₀ τ₁
  · have h' : s.amms.init τ₁ τ₀ := AMMs.init_symm h
    rw [s.mintedprice_of_init o h, s.mintedprice_of_init o h', s.mints.supply_comm τ₀ τ₁]
    simp only [AMMs.coe_r₀, AMMs.coe_r₁]
    ring
  · have h' : ¬s.amms.init τ₁ τ₀ := fun hc ↦ h (AMMs.init_symm hc)
    rw [s.mintedprice_of_not_init o h, s.mintedprice_of_not_init o h']

/-- Networth of user `a` in blockchain state `s` under atomic price oracle `o`
(`Γ.networth` in Listing `list:networth`). -/
noncomputable def networth (s : Γ) (a : A) (o : T → PosReal) : ℝ≥0 :=
  (s.atoms.wallet a).value o + (s.mints.wallet a).value (s.mintedprice o)

theorem networth_eq (s : Γ) (a : A) (o : T → PosReal) :
    s.networth a o = (s.atoms.wallet a).value o + (s.mints.wallet a).value (s.mintedprice o) := by
  rfl

end Γ

namespace A

/-- Economic gain of user `a` under price oracle `o` when moving from state `s` to state `s'`
(`A.gain` in Listing `list:networth`). -/
noncomputable def gain (a : A) (o : T → PosReal) (s s' : Γ) : ℝ :=
  (s'.networth a o : ℝ) - (s.networth a o : ℝ)

theorem gain_eq (a : A) (o : T → PosReal) (s s' : Γ) :
    a.gain o s s' = (s'.networth a o : ℝ) - (s.networth a o : ℝ) := by
  rfl

end A

end Papers.arxiv_2402_06064
