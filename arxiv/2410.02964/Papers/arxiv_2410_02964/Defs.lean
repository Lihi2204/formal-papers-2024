module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingbo Hua, "A Simple Method for Secret-Key
   Generation Between Mobile Users Across Networks", arXiv:2410.02964v1,
   https://arxiv.org/abs/2410.02964v1, DOI: https://doi.org/10.1016/j.sigpro.2024.109744. Original
   paper copyright (c) 2024 Yingbo Hua, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the AAA Secret-Key Generation Method

Formalizes the probabilistic models and information-theoretic quantities of
Yingbo Hua, *A Simple Method for Secret-Key Generation Between Mobile Users Across Networks*
(`arXiv:2410.02964v1`), built on Mathlib's `PMF` and `Real.binEntropy` together with
`CslibFrontier`'s finite Shannon entropy, conditional entropy, biased coin, and product-PMF APIs.

## Main definitions

* `Papers.arxiv_2410_02964.xorBits`: the cumulative XOR key bit `K_j = X_1 ⊕ ⋯ ⊕ X_j`
  (eq. (1)).
* `Papers.arxiv_2410_02964.erasureChannel`, `singleBitJoint`: Eve's binary erasure channel
  with miss probability `μ ∈ [0, 1]` and the joint distribution `(E, X)` (eqs. (6)–(7)).
* `Papers.arxiv_2410_02964.indepStreamJoint`, `indepKeyJoint`, `singleBitEquivocation`,
  `multiBitIndepKeyJoint`, `multiBitIndepEquivocation`: the independent-realization AAA model
  and its key equivocation `ε_j^{(L)}` (eq. (2), Theorem 1).
* `Papers.arxiv_2410_02964.singleFileJoint`, `fileStreamJoint`, `fileKeyJoint`,
  `fileKeyEquivocation`: the file-level intercept AAA model (Theorem 2).
* `Papers.arxiv_2410_02964.binEntropyBits`: base-2 binary entropy
  `h(p) = Real.binEntropy p / log 2`.
* `Papers.arxiv_2410_02964.markovStep`, `markovSource`, `markovStreamJoint`, `markovKeyJoint`,
  `markovEquivocation`: symmetric binary Markov-chain source and AAA equivocation (Section 3.4).
-/

public section

namespace Papers.arxiv_2410_02964

open scoped ENNReal unitInterval
open Cslib.Probability.PMF

/-! ### Cumulative XOR key bits (eq. `(eq:Kj)`) -/

/-- The cumulative XOR `X_1 ⊕ ⋯ ⊕ X_j` of a finite sequence of `j` binary bits, implementing the
AAA key recursion `K_{l,j} = K_{l,j-1} ⊕ X_{l,j}` (`main.tex`, eq. `(eq:Kj)`). -/
def xorBits : {j : ℕ} → (Fin j → Bool) → Bool
  | 0, _ => false
  | _ + 1, x => xor (xorBits (Fin.init x)) (x (Fin.last _))

@[simp]
theorem xorBits_zero (x : Fin 0 → Bool) : xorBits x = false := by rfl

@[simp]
theorem xorBits_succ {j : ℕ} (x : Fin (j + 1) → Bool) :
    xorBits x = xor (xorBits (Fin.init x)) (x (Fin.last j)) := by rfl

theorem xorBits_snoc {j : ℕ} (x : Fin j → Bool) (b : Bool) :
    xorBits (Fin.snoc x b) = xor (xorBits x) b := by
  simp [Fin.init_snoc, Fin.snoc_last]

theorem xorBits_one (x : Fin 1 → Bool) : xorBits x = x 0 := by
  simp [xorBits_succ]

theorem xorBits_two (x : Fin 2 → Bool) : xorBits x = xor (x 0) (x 1) := by
  simp [xorBits_succ, Fin.init]

theorem xorBits_three (x : Fin 3 → Bool) :
    xorBits x = xor (xor (x 0) (x 1)) (x 2) := by
  simp [xorBits_succ, Fin.init]

/-- Flipping a single entry of a bit vector toggles `xorBits` by the XOR of the old and new bit. -/
theorem xorBits_update {j : ℕ} (x : Fin j → Bool) (i : Fin j) (b : Bool) :
    xorBits (Function.update x i b) = xor (xorBits x) (xor (x i) b) := by
  induction j with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ i
    · have hinit : Fin.init (Function.update x (Fin.last n) b) = Fin.init x := by
        funext k
        simp [Fin.init]
      rw [xorBits_succ, xorBits_succ, hinit, Function.update_self]
      cases xorBits (Fin.init x) <;> cases x (Fin.last n) <;> cases b <;> rfl
    · intro k
      have hinit : Fin.init (Function.update x k.castSucc b) =
          Function.update (Fin.init x) k b := by
        funext m
        by_cases hm : m = k
        · subst hm; simp [Fin.init]
        · simp [Fin.init, Function.update_of_ne hm,
            Function.update_of_ne (Fin.castSucc_injective n |>.ne hm)]
      have hlast : Function.update x k.castSucc b (Fin.last n) = x (Fin.last n) :=
        Function.update_of_ne (Fin.castSucc_lt_last k).ne' _ _
      rw [xorBits_succ, xorBits_succ, hinit, hlast, ih (Fin.init x) k]
      change xor (xor (xorBits (Fin.init x)) (xor (x k.castSucc) b)) (x (Fin.last n)) =
        xor (xor (xorBits (Fin.init x)) (x (Fin.last n))) (xor (x k.castSucc) b)
      cases xorBits (Fin.init x) <;> cases x k.castSucc <;> cases b <;> cases x (Fin.last n) <;> rfl

/-- Complementing every bit flips `xorBits` if and only if the length `j` is odd. -/
theorem xorBits_not {j : ℕ} (x : Fin j → Bool) :
    xorBits (fun i ↦ !(x i)) = if j % 2 = 0 then xorBits x else !(xorBits x) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [xorBits_succ, xorBits_succ]
    have hinit : Fin.init (fun i : Fin (n + 1) ↦ !(x i)) = fun i : Fin n ↦ !((Fin.init x) i) := rfl
    rw [hinit, ih (Fin.init x)]
    by_cases hpar : n % 2 = 0
    · have hsucc : (n + 1) % 2 ≠ 0 := by omega
      simp only [hpar, ↓reduceIte, hsucc]
      cases xorBits (Fin.init x) <;> cases x (Fin.last n) <;> rfl
    · have hsucc : (n + 1) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte, hsucc]
      cases xorBits (Fin.init x) <;> cases x (Fin.last n) <;> rfl

/-! ### Binary erasure channel and single-bit joint law (eqs. `(eq:pe1x1)`, `(eq:pe1)`) -/

/-- Eve's binary erasure channel `p(e | x)` with miss/erasure probability `μ ∈ [0, 1]`:
outputs `none` (erasure `†`) with probability `μ`, and `some x` (intercepted bit) with
probability `1 - μ` (`main.tex`, eq. `(eq:pe1x1)`). -/
noncomputable def erasureChannel (μ : I) (x : Bool) : PMF (Option Bool) :=
  (coin μ).map fun erased ↦ if erased then none else some x

theorem erasureChannel_apply_none (μ : I) (x : Bool) :
    erasureChannel μ x none = ENNReal.ofReal μ := by
  rw [erasureChannel, PMF.map_apply, tsum_bool]
  simp [coin_apply]

theorem erasureChannel_apply_some (μ : I) (x y : Bool) :
    erasureChannel μ x (some y) = if y = x then ENNReal.ofReal (1 - μ) else 0 := by
  rw [erasureChannel, PMF.map_apply, tsum_bool]
  by_cases h : y = x <;> simp [coin_apply, h]

theorem erasureChannel_apply_none_toReal (μ : I) (x : Bool) :
    (erasureChannel μ x none).toReal = μ := by
  rw [erasureChannel_apply_none, ENNReal.toReal_ofReal μ.2.1]

theorem erasureChannel_apply_some_toReal (μ : I) (x y : Bool) :
    (erasureChannel μ x (some y)).toReal = if y = x then 1 - (μ : ℝ) else 0 := by
  rw [erasureChannel_apply_some]
  split_ifs <;> simp [sub_nonneg.mpr μ.2.2]

/-- Single-bit marginal distribution `p(e)` of Eve's observation under a uniform input bit `X`
(`main.tex`, eq. `(eq:pe1)`): `none` has probability `μ`, and `some 0`, `some 1` each have
probability `(1 - μ) / 2`. -/
noncomputable def erasureMarginal (μ : I) : PMF (Option Bool) :=
  (coin μ).bind fun erased ↦
    if erased then PMF.pure none else (uniformOfFintype Bool).map some

theorem erasureMarginal_apply_none (μ : I) :
    erasureMarginal μ none = ENNReal.ofReal μ := by
  rw [erasureMarginal, PMF.bind_apply, tsum_bool]
  simp [coin_apply]

theorem erasureMarginal_apply_some (μ : I) (y : Bool) :
    erasureMarginal μ (some y) = ENNReal.ofReal (1 - μ) * (2 : ℝ≥0∞)⁻¹ := by
  rw [erasureMarginal, PMF.bind_apply, tsum_bool]
  simp [coin_apply, map_apply_of_injective _ (Option.some_injective Bool),
    uniformOfFintype_apply]

theorem erasureMarginal_apply_none_toReal (μ : I) :
    (erasureMarginal μ none).toReal = μ := by
  rw [erasureMarginal_apply_none, ENNReal.toReal_ofReal μ.2.1]

theorem erasureMarginal_apply_some_toReal (μ : I) (y : Bool) :
    (erasureMarginal μ (some y)).toReal = (1 - (μ : ℝ)) / 2 := by
  rw [erasureMarginal_apply_some, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr μ.2.2),
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, div_eq_mul_inv]

/-- Single-bit joint distribution of `(E, X)` where `X` is uniform on `Bool` and `E | X` passes
through Eve's erasure channel with erasure probability `μ`. Ordering `E` first aligns with
`Cslib.Probability.PMF.conditionalEntropy`, which computes `H(snd | fst) = H(X | E)`. -/
noncomputable def singleBitJoint (μ : I) : PMF (Option Bool × Bool) :=
  (uniformOfFintype Bool).bind fun x ↦ (erasureChannel μ x).map fun e ↦ (e, x)

theorem singleBitJoint_apply_none (μ : I) (x : Bool) :
    singleBitJoint μ (none, x) = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal μ := by
  rw [singleBitJoint, PMF.bind_apply, tsum_bool]
  cases x <;> simp [uniformOfFintype_apply, PMF.map_apply, erasureChannel_apply_none]

theorem singleBitJoint_apply_some (μ : I) (y x : Bool) :
    singleBitJoint μ (some y, x) =
      if y = x then (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 - μ) else 0 := by
  rw [singleBitJoint, PMF.bind_apply, tsum_bool]
  cases x <;> cases y <;>
    simp [uniformOfFintype_apply, PMF.map_apply, erasureChannel_apply_some]

/-- Posterior kernel of `X` given Eve's observation `e`: uniform on `Bool` after an erasure `none`,
and deterministic `PMF.pure y` after an intercept `some y`. -/
noncomputable def singleBitPosterior : Option Bool → PMF Bool
  | none => uniformOfFintype Bool
  | some y => PMF.pure y

@[simp]
theorem singleBitPosterior_none : singleBitPosterior none = uniformOfFintype Bool := by rfl

@[simp]
theorem singleBitPosterior_some (y : Bool) : singleBitPosterior (some y) = PMF.pure y := by rfl

theorem entropy_singleBitPosterior_none : entropy (singleBitPosterior none) = 1 := by
  simp [singleBitPosterior_none, entropy_uniform]

theorem entropy_singleBitPosterior_some (y : Bool) :
    entropy (singleBitPosterior (some y)) = 0 := by
  simp [singleBitPosterior_some]

/-- Disintegration of `singleBitJoint μ` into Eve's marginal `erasureMarginal μ` and the posterior
kernel `singleBitPosterior`. -/
theorem singleBitJoint_eq_bind_posterior (μ : I) :
    singleBitJoint μ = (erasureMarginal μ).bind fun e ↦ (singleBitPosterior e).map (e, ·) := by
  ext ⟨e, x⟩
  rw [bind_map_prodMk_apply]
  cases e with
  | none =>
    rw [singleBitJoint_apply_none, erasureMarginal_apply_none, singleBitPosterior_none,
      uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, mul_comm]
  | some y =>
    rw [singleBitJoint_apply_some, erasureMarginal_apply_some, singleBitPosterior_some,
      PMF.pure_apply]
    by_cases h : y = x
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

theorem singleBitJoint_map_fst (μ : I) :
    (singleBitJoint μ).map Prod.fst = erasureMarginal μ := by
  rw [singleBitJoint_eq_bind_posterior, map_fst_bind_pair]

theorem singleBitJoint_map_snd (μ : I) :
    (singleBitJoint μ).map Prod.snd = uniformOfFintype Bool := by
  rw [singleBitJoint, PMF.map_bind]
  have h : (fun x ↦ ((erasureChannel μ x).map fun e ↦ (e, x)).map Prod.snd) = PMF.pure := by
    funext x
    rw [PMF.map_comp]
    exact PMF.map_const (erasureChannel μ x) x
  rw [h, PMF.bind_pure]

/-- Single-bit equivocation `H(X | E) = μ` (`main.tex`, eq. `(eq:E1)`). -/
theorem conditionalEntropy_singleBitJoint (μ : I) :
    conditionalEntropy (singleBitJoint μ) = μ := by
  rw [singleBitJoint_eq_bind_posterior, conditionalEntropy_bind_pair, Fintype.sum_option]
  simp [erasureMarginal_apply_none_toReal]

/-! ### Independent-realization AAA models (Theorem 1, eq. `(eq:def_new)`) -/

/-- Joint distribution of `(ℰ_j, 𝒳_j)` for `j` independent bit exchanges with erasure probabilities
`μ : Fin j → I`. -/
noncomputable def indepStreamJoint {j : ℕ} (μ : Fin j → I) :
    PMF ((Fin j → Option Bool) × (Fin j → Bool)) :=
  (pi fun i ↦ singleBitJoint (μ i)).map fun ω ↦ (fun i ↦ (ω i).1, fun i ↦ (ω i).2)

theorem indepStreamJoint_eq_pi_map {j : ℕ} (μ : Fin j → I) :
    indepStreamJoint μ =
      (pi fun i ↦ singleBitJoint (μ i)).map fun ω ↦ (fun i ↦ (ω i).1, fun i ↦ (ω i).2) := by
  rfl

/-- Disintegration of `indepStreamJoint μ` into Eve's product marginal and product posterior. -/
theorem indepStreamJoint_eq_bind_posterior {j : ℕ} (μ : Fin j → I) :
    indepStreamJoint μ =
      (pi fun i ↦ erasureMarginal (μ i)).bind fun e ↦
        (pi fun i ↦ singleBitPosterior (e i)).map (e, ·) := by
  rw [indepStreamJoint]
  have hpi : (pi fun i ↦ singleBitJoint (μ i)) =
      pi fun i ↦ (erasureMarginal (μ i)).bind fun e ↦ (singleBitPosterior e).map (e, ·) := by
    congr 1; funext i; exact singleBitJoint_eq_bind_posterior (μ i)
  rw [hpi, pi_bind_pair]

theorem indepStreamJoint_map_fst {j : ℕ} (μ : Fin j → I) :
    (indepStreamJoint μ).map Prod.fst = pi fun i ↦ erasureMarginal (μ i) := by
  rw [indepStreamJoint_eq_bind_posterior, map_fst_bind_pair]

theorem indepStreamJoint_map_snd {j : ℕ} (μ : Fin j → I) :
    (indepStreamJoint μ).map Prod.snd = uniformOfFintype (Fin j → Bool) := by
  rw [indepStreamJoint, PMF.map_comp, ← pi_uniformOfFintype]
  have h : (Prod.snd ∘ fun ω : ∀ _ : Fin j, Option Bool × Bool ↦
      (fun i ↦ (ω i).1, fun i ↦ (ω i).2)) = fun ω i ↦ (ω i).2 := rfl
  rw [h, ← pi_map]
  congr 1; funext i; exact singleBitJoint_map_snd (μ i)

theorem indepStreamJoint_apply {j : ℕ} (μ : Fin j → I)
    (e : Fin j → Option Bool) (x : Fin j → Bool) :
    indepStreamJoint μ (e, x) = ∏ i, singleBitJoint (μ i) (e i, x i) := by
  let eqv : (Fin j → Option Bool × Bool) ≃ ((Fin j → Option Bool) × (Fin j → Bool)) :=
    { toFun := fun ω ↦ (fun i ↦ (ω i).1, fun i ↦ (ω i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  change ((pi fun i ↦ singleBitJoint (μ i)).map eqv) (e, x) = _
  rw [map_equiv_apply, pi_apply]
  rfl

/-- Joint distribution of `(ℰ_j, K_j)` where `K_j = xorBits 𝒳_j` is the AAA key bit at time `j`. -/
noncomputable def indepKeyJoint {j : ℕ} (μ : Fin j → I) :
    PMF ((Fin j → Option Bool) × Bool) :=
  (indepStreamJoint μ).map fun p ↦ (p.1, xorBits p.2)

theorem indepKeyJoint_eq_map {j : ℕ} (μ : Fin j → I) :
    indepKeyJoint μ = (indepStreamJoint μ).map fun p ↦ (p.1, xorBits p.2) := by rfl

theorem indepKeyJoint_eq_bind_posterior {j : ℕ} (μ : Fin j → I) :
    indepKeyJoint μ =
      (pi fun i ↦ erasureMarginal (μ i)).bind fun e ↦
        ((pi fun i ↦ singleBitPosterior (e i)).map xorBits).map (e, ·) := by
  rw [indepKeyJoint, indepStreamJoint_eq_bind_posterior, PMF.map_bind]
  congr 1; funext e
  rw [PMF.map_comp, PMF.map_comp]
  rfl

/-- Equivocation `ε_j = H(K_j | ℰ_j)` (in bits) of a single AAA key bit at time `j` under
independent bit exchanges with erasure probabilities `μ`. -/
noncomputable def singleBitEquivocation {j : ℕ} (μ : Fin j → I) : ℝ :=
  conditionalEntropy (indepKeyJoint μ)

theorem singleBitEquivocation_eq_conditionalEntropy {j : ℕ} (μ : Fin j → I) :
    singleBitEquivocation μ = conditionalEntropy (indepKeyJoint μ) := by rfl

/-- Full `L`-bit independent-realization stream joint distribution `(ℰ_j^{(L)}, 𝒳_j^{(L)})`
for Theorem 1, where each `(X_{l,i}, E_{l,i})` is independent across `l` and `i`. -/
noncomputable def multiBitIndepStreamJoint {L j : ℕ} (μ : Fin L → Fin j → I) :
    PMF ((Fin L → Fin j → Option Bool) × (Fin L → Fin j → Bool)) :=
  (pi fun l ↦ indepStreamJoint (μ l)).map fun ω ↦ (fun l ↦ (ω l).1, fun l ↦ (ω l).2)

/-- Full `L`-bit independent-realization key joint distribution `(ℰ_j^{(L)}, 𝒦_j^{(L)})`. -/
noncomputable def multiBitIndepKeyJoint {L j : ℕ} (μ : Fin L → Fin j → I) :
    PMF ((Fin L → Fin j → Option Bool) × (Fin L → Bool)) :=
  (multiBitIndepStreamJoint μ).map fun p ↦ (p.1, fun l ↦ xorBits (p.2 l))

theorem multiBitIndepKeyJoint_eq_pi_map {L j : ℕ} (μ : Fin L → Fin j → I) :
    multiBitIndepKeyJoint μ =
      (pi fun l ↦ indepKeyJoint (μ l)).map fun ω ↦ (fun l ↦ (ω l).1, fun l ↦ (ω l).2) := by
  rw [multiBitIndepKeyJoint, multiBitIndepStreamJoint, PMF.map_comp]
  have hpi : (pi fun l ↦ indepKeyJoint (μ l)) =
      (pi fun l ↦ indepStreamJoint (μ l)).map fun ω l ↦ ((ω l).1, xorBits (ω l).2) :=
    pi_map (fun l ↦ indepStreamJoint (μ l)) (fun _ p ↦ (p.1, xorBits p.2))
  rw [hpi, PMF.map_comp]
  rfl

/-- Key equivocation `ε_j^{(L)} = H(𝒦_j^{(L)} | ℰ_j^{(L)})` (in bits) for Theorem 1
(`main.tex`, eq. `(eq:def_new)`). -/
noncomputable def multiBitIndepEquivocation {L j : ℕ} (μ : Fin L → Fin j → I) : ℝ :=
  conditionalEntropy (multiBitIndepKeyJoint μ)

theorem multiBitIndepEquivocation_eq_conditionalEntropy {L j : ℕ} (μ : Fin L → Fin j → I) :
    multiBitIndepEquivocation μ = conditionalEntropy (multiBitIndepKeyJoint μ) := by rfl

/-! ### File-level intercept AAA model (Theorem 2) -/

/-- Joint distribution of Eve's observation and the `L` uniform random bits chosen from a single
file `i` that is missed (erased) as a whole with probability `μ` and intercepted as a whole with
probability `1 - μ` (`main.tex`, Theorem 2). -/
noncomputable def singleFileJoint (L : ℕ) (μ : I) :
    PMF ((Fin L → Option Bool) × (Fin L → Bool)) :=
  (uniformOfFintype (Fin L → Bool)).bind fun x ↦
    (coin μ).map fun erased ↦ (fun l ↦ if erased then none else some (x l), x)

/-- Marginal distribution of Eve's file-level observation (`none` when file is missed, `some x`
when file is intercepted). -/
noncomputable def fileObsMarginal (L : ℕ) (μ : I) : PMF (Option (Fin L → Bool)) :=
  (coin μ).bind fun erased ↦
    if erased then PMF.pure none else (uniformOfFintype (Fin L → Bool)).map some

theorem fileObsMarginal_apply_none (L : ℕ) (μ : I) :
    fileObsMarginal L μ none = ENNReal.ofReal μ := by
  rw [fileObsMarginal, PMF.bind_apply, tsum_bool]
  simp [coin_apply]

theorem fileObsMarginal_apply_some (L : ℕ) (μ : I) (x : Fin L → Bool) :
    fileObsMarginal L μ (some x) =
      ENNReal.ofReal (1 - μ) * (Fintype.card (Fin L → Bool) : ℝ≥0∞)⁻¹ := by
  rw [fileObsMarginal, PMF.bind_apply, tsum_bool]
  simp [coin_apply, map_apply_of_injective _ (Option.some_injective _), uniformOfFintype_apply]

theorem fileObsMarginal_apply_none_toReal (L : ℕ) (μ : I) :
    (fileObsMarginal L μ none).toReal = μ := by
  rw [fileObsMarginal_apply_none, ENNReal.toReal_ofReal μ.2.1]

/-- Posterior distribution of the `L` bits of a single file given Eve's file-level observation. -/
noncomputable def fileBitPosterior (L : ℕ) : Option (Fin L → Bool) → PMF (Fin L → Bool)
  | none => uniformOfFintype (Fin L → Bool)
  | some x => PMF.pure x

@[simp]
theorem fileBitPosterior_none (L : ℕ) :
    fileBitPosterior L none = uniformOfFintype (Fin L → Bool) := by rfl

@[simp]
theorem fileBitPosterior_some (L : ℕ) (x : Fin L → Bool) :
    fileBitPosterior L (some x) = PMF.pure x := by rfl

/-- Embed a file-level observation `Option (Fin L → Bool)` as a per-bit observation vector
`Fin L → Option Bool`. -/
def encodeFileObs {L : ℕ} : Option (Fin L → Bool) → (Fin L → Option Bool)
  | none => fun _ ↦ none
  | some x => fun l ↦ some (x l)

theorem encodeFileObs_injective {L : ℕ} (hL : 0 < L) :
    Function.Injective (encodeFileObs (L := L)) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y =>
      have h0 := congrFun hab ⟨0, hL⟩
      simp [encodeFileObs] at h0
  | some x =>
    cases b with
    | none =>
      have h0 := congrFun hab ⟨0, hL⟩
      simp [encodeFileObs] at h0
    | some y =>
      congr 1; funext l
      have hl := congrFun hab l
      simpa [encodeFileObs] using hl

/-- Disintegration of `singleFileJoint L μ` via `fileObsMarginal` and `fileBitPosterior`. -/
theorem singleFileJoint_eq_bind_posterior (L : ℕ) (μ : I) :
    singleFileJoint L μ =
      (fileObsMarginal L μ).bind fun e ↦
        (fileBitPosterior L e).map fun x ↦ (encodeFileObs e, x) := by
  rw [singleFileJoint, fileObsMarginal, PMF.bind_bind]
  trans (coin μ).bind fun erased ↦
      (uniformOfFintype (Fin L → Bool)).map fun x ↦
        (fun l ↦ if erased then none else some (x l), x)
  · simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
  · congr 1; funext erased
    cases erased
    · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def, fileBitPosterior_some, encodeFileObs]
    · simp only [↓reduceIte, PMF.pure_bind, fileBitPosterior_none, encodeFileObs]

/-- Joint distribution of `(ℰ_j^{(L)}, 𝒳_j^{(L)})` across `j` independent files with miss
probabilities `μ : Fin j → I` (`main.tex`, Theorem 2). -/
noncomputable def fileStreamJoint (L : ℕ) {j : ℕ} (μ : Fin j → I) :
    PMF ((Fin L → Fin j → Option Bool) × (Fin L → Fin j → Bool)) :=
  (pi fun i ↦ singleFileJoint L (μ i)).map fun ω ↦ (fun l i ↦ (ω i).1 l, fun l i ↦ (ω i).2 l)

/-- Joint distribution of `(ℰ_j^{(L)}, 𝒦_j^{(L)})` for the file-level intercept model
(`main.tex`, Theorem 2). -/
noncomputable def fileKeyJoint (L : ℕ) {j : ℕ} (μ : Fin j → I) :
    PMF ((Fin L → Fin j → Option Bool) × (Fin L → Bool)) :=
  (fileStreamJoint L μ).map fun p ↦ (p.1, fun l ↦ xorBits (p.2 l))

/-- Disintegration of `fileKeyJoint L μ` into independent file observations and key-vector
posteriors. -/
theorem fileKeyJoint_eq_bind_posterior (L : ℕ) {j : ℕ} (μ : Fin j → I) :
    fileKeyJoint L μ =
      (pi fun i ↦ fileObsMarginal L (μ i)).bind fun e ↦
        ((pi fun i ↦ fileBitPosterior L (e i)).map fun x l ↦ xorBits (fun i ↦ x i l)).map
          fun k ↦ (fun l i ↦ encodeFileObs (e i) l, k) := by
  rw [fileKeyJoint, fileStreamJoint, PMF.map_comp]
  have hpi : (pi fun i ↦ singleFileJoint L (μ i)) =
      (pi fun i ↦ fileObsMarginal L (μ i)).bind fun e ↦
        pi fun i ↦ (fileBitPosterior L (e i)).map fun x ↦ (encodeFileObs (e i), x) := by
    have h1 : (pi fun i ↦ singleFileJoint L (μ i)) =
        pi fun i ↦ (fileObsMarginal L (μ i)).bind fun e ↦
          (fileBitPosterior L e).map fun x ↦ (encodeFileObs e, x) := by
      congr 1; funext i; exact singleFileJoint_eq_bind_posterior L (μ i)
    rw [h1, pi_bind]
  rw [hpi, PMF.map_bind]
  congr 1; funext e
  have h2 : (pi fun i ↦ (fileBitPosterior L (e i)).map fun x ↦ (encodeFileObs (e i), x)) =
      (pi fun i ↦ fileBitPosterior L (e i)).map fun x i ↦ (encodeFileObs (e i), x i) := by
    rw [← pi_map]
  rw [h2, PMF.map_comp, PMF.map_comp]
  rfl

/-- Key equivocation `ε_j^{(L)} = H(𝒦_j^{(L)} | ℰ_j^{(L)})` (in bits) for Theorem 2. -/
noncomputable def fileKeyEquivocation (L : ℕ) {j : ℕ} (μ : Fin j → I) : ℝ :=
  conditionalEntropy (fileKeyJoint L μ)

theorem fileKeyEquivocation_eq_conditionalEntropy (L : ℕ) {j : ℕ} (μ : Fin j → I) :
    fileKeyEquivocation L μ = conditionalEntropy (fileKeyJoint L μ) := by rfl

/-! ### Base-2 binary entropy `h(p)` -/

/-- Base-2 binary entropy function `h(p) = -p log₂ p - (1 - p) log₂ (1 - p)`, built directly from
Mathlib's natural-logarithm `Real.binEntropy`. -/
noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

theorem binEntropyBits_eq_div_log_two (p : ℝ) :
    binEntropyBits p = Real.binEntropy p / Real.log 2 := by rfl

@[simp]
theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits]

@[simp]
theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits]

theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [binEntropyBits, one_div, Real.binEntropy_two_inv, div_self hlog]

@[simp]
theorem binEntropyBits_one_sub (p : ℝ) : binEntropyBits (1 - p) = binEntropyBits p := by
  simp [binEntropyBits]

theorem binEntropyBits_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : 0 ≤ binEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp₀ hp₁) (Real.log_nonneg (by norm_num))

theorem binEntropyBits_le_one (p : ℝ) : binEntropyBits p ≤ 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropyBits, div_le_one hlog]
  exact Real.binEntropy_le_log_two

theorem binEntropyBits_eq_one_iff (p : ℝ) : binEntropyBits p = 1 ↔ p = 1 / 2 := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [binEntropyBits, div_eq_one_iff_eq hlog, Real.binEntropy_eq_log_two, one_div]

theorem binEntropyBits_lt_one_iff (p : ℝ) : binEntropyBits p < 1 ↔ p ≠ 1 / 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropyBits, div_lt_one hlog, Real.binEntropy_lt_log_two, one_div]

/-- The Shannon entropy of `Cslib.Probability.PMF.coin p` in bits equals `binEntropyBits p`. -/
theorem entropy_coin (p : I) : entropy (coin p) = binEntropyBits p := by
  rw [entropy_eq_sum, Fintype.sum_bool, binEntropyBits,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [coin_apply_toReal]

/-! ### Symmetric binary Markov-chain model (Section 3.4) -/

/-- One transition step of the symmetric binary Markov chain (`main.tex`, Section 3.4):
stays at `x` with probability `α` and flips to `!x` with probability `1 - α`. -/
noncomputable def markovStep (α : I) (x : Bool) : PMF Bool :=
  (coin α).map fun stay ↦ if stay then x else !x

theorem markovStep_apply (α : I) (x y : Bool) :
    markovStep α x y = if y = x then ENNReal.ofReal α else ENNReal.ofReal (1 - α) := by
  rw [markovStep, PMF.map_apply, tsum_bool]
  cases x <;> cases y <;> simp [coin_apply]

theorem markovStep_apply_toReal (α : I) (x y : Bool) :
    (markovStep α x y).toReal = if y = x then (α : ℝ) else 1 - α := by
  rw [markovStep_apply]
  split_ifs <;> simp [α.2.1, sub_nonneg.mpr α.2.2]

theorem markovStep_symm (α : I) (x y : Bool) :
    markovStep α x y = markovStep α y x := by
  rw [markovStep_apply, markovStep_apply]
  simp [eq_comm]

theorem markovStep_half {α : I} (hα : (α : ℝ) = 1 / 2) (x : Bool) :
    markovStep α x = uniformOfFintype Bool := by
  ext y
  rw [markovStep_apply, uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  have h1 : (1 : ℝ) - α = 1 / 2 := by rw [hα]; norm_num
  split_ifs
  · rw [hα, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  · rw [h1, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- Symmetric binary Markov chain `𝒳_{n+1} = (X_1, …, X_{n+1})` with uniform initial bit
`p(x_1) = 1/2` and transition stay probabilities `α : Fin n → I` (`main.tex`, Section 3.4). -/
noncomputable def markovSource : {n : ℕ} → (Fin n → I) → PMF (Fin (n + 1) → Bool)
  | 0, _ => (uniformOfFintype Bool).map fun x _ ↦ x
  | _ + 1, α =>
    (markovSource (Fin.init α)).bind fun xs ↦
      (markovStep (α (Fin.last _)) (xs (Fin.last _))).map fun x ↦ Fin.snoc xs x

theorem markovSource_zero (α : Fin 0 → I) :
    markovSource α = (uniformOfFintype Bool).map fun x _ ↦ x := by rfl

theorem markovSource_succ {n : ℕ} (α : Fin (n + 1) → I) :
    markovSource α =
      (markovSource (Fin.init α)).bind fun xs ↦
        (markovStep (α (Fin.last n)) (xs (Fin.last n))).map fun x ↦ Fin.snoc xs x := by rfl

/-- Pointwise probability mass of the Markov chain `markovSource α` on any bit trajectory `x`. -/
theorem markovSource_apply {n : ℕ} (α : Fin n → I) (x : Fin (n + 1) → Bool) :
    markovSource α x =
      (2 : ℝ≥0∞)⁻¹ * ∏ i : Fin n, markovStep (α i) (x i.castSucc) (x i.succ) := by
  induction n with
  | zero =>
    rw [markovSource_zero, Fin.prod_univ_zero, mul_one]
    have hbij : Function.Injective (fun (b : Bool) (_ : Fin 1) ↦ b) :=
      fun _ _ h ↦ congrFun h 0
    have hxeq : x = fun _ ↦ x 0 := by funext i; rw [Fin.eq_zero i]
    conv_lhs => rw [hxeq]
    rw [map_apply_of_injective _ hbij, uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  | succ k ih =>
    rw [markovSource_succ, PMF.bind_apply]
    have hsingle : ∀ xs : Fin (k + 1) → Bool, xs ≠ Fin.init x →
        markovSource (Fin.init α) xs *
          ((markovStep (α (Fin.last k)) (xs (Fin.last k))).map (Fin.snoc xs)) x = 0 := by
      intro xs hne
      have hzero : ((markovStep (α (Fin.last k)) (xs (Fin.last k))).map (Fin.snoc xs)) x = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun b ↦ ?_
        split_ifs with hx
        · exfalso
          apply hne
          have := congrArg Fin.init hx
          simpa [Fin.init_snoc] using this.symm
        · rfl
      rw [hzero, mul_zero]
    rw [tsum_eq_single (Fin.init x) hsingle]
    have hinj : Function.Injective (Fin.snoc (Fin.init x)) := by
      intro b₁ b₂ h
      have := congrFun h (Fin.last (k + 1))
      simpa [Fin.snoc_last] using this
    have hmap :=
      map_apply_of_injective (markovStep (α (Fin.last k)) (Fin.init x (Fin.last k))) hinj
        (x (Fin.last (k + 1)))
    rw [Fin.snoc_init_self] at hmap
    rw [hmap, ih (Fin.init α) (Fin.init x), mul_assoc, Fin.prod_univ_castSucc]
    rfl

/-- Product binary erasure channel acting independently on each coordinate of a bit vector `x`. -/
noncomputable def erasureVector {j : ℕ} (μ : Fin j → I) (x : Fin j → Bool) :
    PMF (Fin j → Option Bool) :=
  pi fun i ↦ erasureChannel (μ i) (x i)

theorem erasureVector_apply {j : ℕ} (μ : Fin j → I)
    (x : Fin j → Bool) (e : Fin j → Option Bool) :
    erasureVector μ x e = ∏ i, erasureChannel (μ i) (x i) (e i) :=
  pi_apply _ _

/-- Joint distribution of `(ℰ_{n+1}, 𝒳_{n+1})` under the symmetric binary Markov source
`markovSource α` and independent per-bit erasure channels `μ` (`main.tex`, Section 3.4). -/
noncomputable def markovStreamJoint {n : ℕ} (μ : Fin (n + 1) → I) (α : Fin n → I) :
    PMF ((Fin (n + 1) → Option Bool) × (Fin (n + 1) → Bool)) :=
  (markovSource α).bind fun x ↦ (erasureVector μ x).map fun e ↦ (e, x)

theorem markovStreamJoint_apply {n : ℕ} (μ : Fin (n + 1) → I) (α : Fin n → I)
    (e : Fin (n + 1) → Option Bool) (x : Fin (n + 1) → Bool) :
    markovStreamJoint μ α (e, x) =
      markovSource α x * ∏ i, erasureChannel (μ i) (x i) (e i) := by
  rw [markovStreamJoint, PMF.bind_apply]
  rw [tsum_eq_single x]
  · rw [map_apply_of_injective _ (Prod.mk_left_injective x), erasureVector_apply]
  · intro x' hx'
    have hzero : ((erasureVector μ x').map fun e' ↦ (e', x')) (e, x) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun e' ↦ ?_
      split_ifs with h
      · exact absurd (Prod.mk.inj h).2.symm hx'
      · rfl
    rw [hzero, mul_zero]

/-- Joint distribution of `(ℰ_{n+1}, K_{n+1})` under the symmetric binary Markov source. -/
noncomputable def markovKeyJoint {n : ℕ} (μ : Fin (n + 1) → I) (α : Fin n → I) :
    PMF ((Fin (n + 1) → Option Bool) × Bool) :=
  (markovStreamJoint μ α).map fun p ↦ (p.1, xorBits p.2)

theorem markovKeyJoint_eq_map {n : ℕ} (μ : Fin (n + 1) → I) (α : Fin n → I) :
    markovKeyJoint μ α = (markovStreamJoint μ α).map fun p ↦ (p.1, xorBits p.2) := by rfl

/-- Key equivocation `ε_{n+1} = H(K_{n+1} | ℰ_{n+1})` (in bits) under the symmetric binary
Markov source (`main.tex`, Section 3.4). -/
noncomputable def markovEquivocation {n : ℕ} (μ : Fin (n + 1) → I) (α : Fin n → I) : ℝ :=
  conditionalEntropy (markovKeyJoint μ α)

theorem markovEquivocation_eq_conditionalEntropy {n : ℕ} (μ : Fin (n + 1) → I) (α : Fin n → I) :
    markovEquivocation μ α = conditionalEntropy (markovKeyJoint μ α) := by rfl

end Papers.arxiv_2410_02964
