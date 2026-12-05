module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "An XOR Lemma for
   Deterministic Communication Complexity", arXiv:2407.01802, https://arxiv.org/abs/2407.01802.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.Uniform
public import PaperLib.Computability.CommunicationComplexity.MonochromaticCover
public import PaperLib.Computability.CommunicationComplexity.ProtocolBalancing

import CslibFrontier.Computability.Communication.AhoUllmanYannakakis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Definitions and Preliminaries for `arXiv:2407.01802`

This module formalizes the core communication-complexity definitions (`f^n`, `f^{⊕ n}`, `D(f)`,
`C(f)`, and `rk(f)`) from Section 1 and the information-theoretic, linear-algebraic, and
protocol-balancing preliminaries (Proposition 5, the entropy chain rule, Lemma 6, Proposition 7,
and Lemma 8) from Section 2 of Siddharth Iyer and Anup Rao, *"An XOR Lemma for Deterministic
Communication Complexity"* (`arXiv:2407.01802`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_01802

open Cslib Cslib.Communication Cslib.Probability.PMF PaperLib PaperLib.Communication Finset

section Definitions

variable {X Y Z : Type*}

/-- The `n`-fold direct product `f^n : (Fin n → X) → (Fin n → Y) → (Fin n → Z)` evaluating `f`
independently on `n` coordinate pairs (`main.tex`, line 25). -/
@[expose]
def directProduct (f : X → Y → Z) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) : Fin n → Z :=
  fun i ↦ f (x i) (y i)

@[simp]
theorem directProduct_apply (f : X → Y → Z) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) (i : Fin n) :
    directProduct f n x y i = f (x i) (y i) :=
  rfl

/-- The `n`-fold XOR function `f^{⊕ n} : (Fin n → X) → (Fin n → Y) → Bool` computing the parity
`f(x_1, y_1) ⊕ ⋯ ⊕ f(x_n, y_n)` of `n` independent evaluations of `f` (`main.tex`, line 26). -/
@[expose]
def xorPower (f : X → Y → Bool) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) : Bool :=
  Cslib.parity n (directProduct f n x y)

@[simp]
theorem xorPower_eq_parity_directProduct (f : X → Y → Bool) (n : ℕ) (x : Fin n → X)
    (y : Fin n → Y) :
    xorPower f n x y = Cslib.parity n (directProduct f n x y) :=
  rfl

theorem xorPower_zero (f : X → Y → Bool) (x : Fin 0 → X) (y : Fin 0 → Y) :
    xorPower f 0 x y = false := by
  simp [xorPower, Cslib.parity]

theorem xorPower_one (f : X → Y → Bool) (x : Fin 1 → X) (y : Fin 1 → Y) :
    xorPower f 1 x y = f (x 0) (y 0) := by
  simp [xorPower, Cslib.parity, Cslib.parityOn_eq_sum]

/-- Deterministic communication complexity `D(f)` as a natural number on finite domains, taking the
`toNat` projection of `Cslib.Communication.Protocol.ecomplexityFun f`. -/
noncomputable abbrev detCommComplexity (f : X → Y → Z) : ℕ :=
  (Protocol.ecomplexityFun f).toNat

/-- Minimum monochromatic rectangle cover number `C(f)` as a natural number on finite domains,
taking the `toNat` projection of `PaperLib.Communication.monochromaticCoverNumber f`. -/
noncomputable abbrev rectCoverNumber (f : X → Y → Z) : ℕ :=
  (monochromaticCoverNumber f).toNat

/-- Sign-matrix rank `rk(f)` over `ℝ`, defined as the rank of the `±1` matrix
`M_{x,y} = (-1)^{f(x,y)}` (`Cslib.Communication.signMatrix ℝ f`, `main.tex`, line 36). -/
noncomputable abbrev signRank [Fintype Y] (f : X → Y → Bool) : ℕ :=
  (signMatrix ℝ f).rank

end Definitions

section IntroFacts

variable {X Y : Type*}

/-- On finite input types with a nonempty output type, `Protocol.ecomplexityFun f` is finite. -/
theorem ecomplexityFun_ne_top [Finite X] [Finite Y] {Z : Type*} [Nonempty Z] (f : X → Y → Z) :
    Protocol.ecomplexityFun f ≠ ⊤ := by
  obtain ⟨p, hp, _⟩ := exists_minimal_tiling f
  rw [← hp]
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) p.ecomplexityFun_run_le

/-- On finite input types with a nonempty output type, casting `detCommComplexity f` back to `ℕ∞`
recovers `Protocol.ecomplexityFun f`. -/
@[simp]
theorem coe_detCommComplexity [Finite X] [Finite Y] {Z : Type*} [Nonempty Z] (f : X → Y → Z) :
    (detCommComplexity f : ℕ∞) = Protocol.ecomplexityFun f :=
  ENat.natCast_toNat (ecomplexityFun_ne_top f)

/-- On finite input types, casting `rectCoverNumber f` back to `ℕ∞` recovers
`monochromaticCoverNumber f`. -/
@[simp]
theorem coe_rectCoverNumber [Finite X] [Finite Y] {Z : Type*} (f : X → Y → Z) :
    (rectCoverNumber f : ℕ∞) = monochromaticCoverNumber f :=
  ENat.natCast_toNat (monochromaticCoverNumber_ne_top f)

/-- Every protocol for `f^n` computes `f^{⊕ n}` by applying parity to the leaf labels, so
`D(f^{⊕ n}) ≤ D(f^n)` (`main.tex`, line 28). -/
theorem ecomplexityFun_xorPower_le_directProduct (f : X → Y → Bool) (n : ℕ) :
    Protocol.ecomplexityFun (xorPower f n) ≤ Protocol.ecomplexityFun (directProduct f n) :=
  Protocol.ecomplexityFun_map_le (Cslib.parity n) (directProduct f n)

/-- Natural-number form of `D(f^{⊕ n}) ≤ D(f^n)` on finite domains (`main.tex`, line 28). -/
theorem detCommComplexity_xorPower_le_directProduct [Finite X] [Finite Y] (f : X → Y → Bool)
    (n : ℕ) :
    detCommComplexity (xorPower f n) ≤ detCommComplexity (directProduct f n) := by
  have hle := ecomplexityFun_xorPower_le_directProduct f n
  rw [← coe_detCommComplexity (xorPower f n), ← coe_detCommComplexity (directProduct f n)] at hle
  exact_mod_cast hle

/-- For single-bit XOR `xor : Bool → Bool → Bool` and any `n ≥ 1`, the `n`-fold XOR `xor^{⊕ n}` has
deterministic communication complexity `2` (`main.tex`, lines 28–29). -/
theorem detCommComplexity_xorPower_bne {n : ℕ} (hn : 1 ≤ n) :
    detCommComplexity (xorPower (bne : Bool → Bool → Bool) n) = 2 := by
  let bxor : Bool → Bool → Bool := bne
  change detCommComplexity (xorPower bxor n) = 2
  have hxor_eq : ∀ (x y : Fin n → Bool),
      xorPower bxor n x y = (Cslib.parity n x != Cslib.parity n y) := by
    intro x y
    have hxy : directProduct bxor n x y = x + y := by
      funext i
      exact (Bool.add_eq_xor (x i) (y i)).symm
    rw [xorPower, hxy, Cslib.parity, Cslib.parityOn_add]
  apply le_antisymm
  · let p : Protocol (Fin n → Bool) (Fin n → Bool) Bool :=
      .alice (Cslib.parity n)
        (.bob (Cslib.parity n) (.output false) (.output true))
        (.bob (Cslib.parity n) (.output true) (.output false))
    have hrun : p.run = xorPower bxor n := by
      funext x y
      rw [hxor_eq]
      cases hx : Cslib.parity n x <;> cases hy : Cslib.parity n y <;> simp [p, hx, hy]
    have hle : Protocol.ecomplexityFun (xorPower bxor n) ≤ (2 : ℕ) :=
      Protocol.ecomplexityFun_le_iff.mpr ⟨p, hrun, by simp [p]⟩
    rw [← coe_detCommComplexity (xorPower bxor n)] at hle
    exact_mod_cast hle
  · have hge : (2 : ℕ∞) ≤ Protocol.ecomplexityFun (xorPower bxor n) := by
      refine Protocol.le_ecomplexityFun_iff.mpr fun p hp ↦ ?_
      by_contra hlt
      push Not at hlt
      have hlt_nat : p.depth < 2 := by exact_mod_cast (hlt : (p.depth : ℕ∞) < (2 : ℕ))
      have hd : p.depth ≤ 1 := by omega
      let i₀ : Fin n := ⟨0, hn⟩
      let z : Fin n → Bool := fun _ ↦ false
      let e : Fin n → Bool := Function.update z i₀ true
      have hz : Cslib.parity n z = false := by simp [z, Cslib.parity, Cslib.parityOn]
      have he : Cslib.parity n e = true := by
        simpa [e, z, hz] using Cslib.parity_update_not z i₀
      have h00 : p.run z z = false := by rw [hp, hxor_eq]; simp [hz]
      have h10 : p.run e z = true := by rw [hp, hxor_eq]; simp [hz, he]
      have h01 : p.run z e = true := by rw [hp, hxor_eq]; simp [hz, he]
      cases p with
      | output b =>
        simp only [Protocol.run_output] at h00 h10
        exact Bool.false_ne_true (h00.symm.trans h10)
      | alice send p₀ p₁ =>
        simp only [Protocol.depth_alice] at hd
        have hd₀ : p₀.depth = 0 := by omega
        have hd₁ : p₁.depth = 0 := by omega
        have hc₀ : ∀ x y₁ y₂, p₀.run x y₁ = p₀.run x y₂ := by
          cases p₀ with
          | output b => intro _ _ _; rfl
          | alice _ _ _ | bob _ _ _ => simp at hd₀
        have hc₁ : ∀ x y₁ y₂, p₁.run x y₁ = p₁.run x y₂ := by
          cases p₁ with
          | output b => intro _ _ _; rfl
          | alice _ _ _ | bob _ _ _ => simp at hd₁
        have heq : (Protocol.alice send p₀ p₁).run z z = (Protocol.alice send p₀ p₁).run z e := by
          cases hsend : send z
          · simp only [Protocol.run_alice, hsend, Bool.cond_false]
            exact hc₀ z z e
          · simp only [Protocol.run_alice, hsend, Bool.cond_true]
            exact hc₁ z z e
        exact Bool.false_ne_true (h00.symm.trans (heq.trans h01))
      | bob send p₀ p₁ =>
        simp only [Protocol.depth_bob] at hd
        have hd₀ : p₀.depth = 0 := by omega
        have hd₁ : p₁.depth = 0 := by omega
        have hc₀ : ∀ x₁ x₂ y, p₀.run x₁ y = p₀.run x₂ y := by
          cases p₀ with
          | output b => intro _ _ _; rfl
          | alice _ _ _ | bob _ _ _ => simp at hd₀
        have hc₁ : ∀ x₁ x₂ y, p₁.run x₁ y = p₁.run x₂ y := by
          cases p₁ with
          | output b => intro _ _ _; rfl
          | alice _ _ _ | bob _ _ _ => simp at hd₁
        have heq : (Protocol.bob send p₀ p₁).run z z = (Protocol.bob send p₀ p₁).run e z := by
          cases hsend : send z
          · simp only [Protocol.run_bob, hsend, Bool.cond_false]
            exact hc₀ z e z
          · simp only [Protocol.run_bob, hsend, Bool.cond_true]
            exact hc₁ z e z
        exact Bool.false_ne_true (h00.symm.trans (heq.trans h10))
    rw [← coe_detCommComplexity (xorPower bxor n)] at hge
    exact_mod_cast hge

/-- Single-bit XOR `bne : Bool → Bool → Bool` has deterministic communication complexity `2`
(`main.tex`, line 29). -/
theorem detCommComplexity_bne : detCommComplexity (bne : Bool → Bool → Bool) = 2 := by
  let bxor : Bool → Bool → Bool := bne
  have h1 := detCommComplexity_xorPower_bne (n := 1) le_rfl
  have hle1 : Protocol.ecomplexityFun bxor ≤ Protocol.ecomplexityFun (xorPower bxor 1) := by
    have hfun : bxor = fun b₁ b₂ ↦ xorPower bxor 1 (fun _ ↦ b₁) (fun _ ↦ b₂) := by
      funext b₁ b₂
      exact (xorPower_one bxor (fun _ ↦ b₁) (fun _ ↦ b₂)).symm
    conv_lhs => rw [hfun]
    exact Protocol.ecomplexityFun_comap_le (xorPower bxor 1) (fun b _ ↦ b) (fun b _ ↦ b)
  have hle2 : Protocol.ecomplexityFun (xorPower bxor 1) ≤ Protocol.ecomplexityFun bxor := by
    have hfun : xorPower bxor 1 = fun (x y : Fin 1 → Bool) ↦ bxor (x 0) (y 0) := by
      funext x y
      exact xorPower_one bxor x y
    rw [hfun]
    exact Protocol.ecomplexityFun_comap_le bxor (fun x : Fin 1 → Bool ↦ x 0)
      (fun y : Fin 1 → Bool ↦ y 0)
  have heq : detCommComplexity bxor = detCommComplexity (xorPower bxor 1) :=
    congrArg ENat.toNat (le_antisymm hle1 hle2)
  exact heq.trans h1

/-- Standard cover lower bound `log₂ C(f) ≤ D(f)` (`main.tex`, line 30). -/
theorem logb_rectCoverNumber_le_detCommComplexity [Finite X] [Finite Y] {Z : Type*} [Nonempty Z]
    (f : X → Y → Z) :
    Real.logb 2 (rectCoverNumber f : ℝ) ≤ (detCommComplexity f : ℝ) :=
  logb_monochromaticCoverNumber_le_ecomplexityFun f

/-- Standard sign-rank lower bound `log₂ rk(f) ≤ D(f)` (`main.tex`, line 56). -/
theorem logb_signRank_le_detCommComplexity [Finite X] [Fintype Y] (f : X → Y → Bool) :
    Real.logb 2 (signRank f : ℝ) ≤ (detCommComplexity f : ℝ) := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ecomplexityFun_ne_top f)
  obtain ⟨p, hp_run, hp_depth⟩ := Protocol.ecomplexityFun_le_iff.mp hd.ge
  have hrank : signRank f ≤ 2 ^ d :=
    (p.rank_signMatrix_le_two_pow (R := ℝ) hp_run).trans
      (Nat.pow_le_pow_right (by norm_num) hp_depth)
  rw [detCommComplexity, ← hd, ENat.toNat_natCast]
  rcases Nat.eq_zero_or_pos (signRank f) with hr0 | hr_pos
  · simp [hr0]
  · calc Real.logb 2 (signRank f : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ d) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hr_pos)
            (by exact_mod_cast hrank)
      _ = d := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- On nonempty domains, `1 ≤ rk(f)` since every entry of `signMatrix ℝ f` is `±1 ≠ 0`. -/
theorem one_le_signRank [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool) :
    1 ≤ signRank f := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  by_contra hlt
  dsimp [signRank] at hlt
  have hr0 : (signMatrix ℝ f).rank = 0 := by omega
  have hzero : signMatrix ℝ f = 0 := Matrix.rank_eq_zero_iff.mp hr0
  have hxy := congrFun (congrFun hzero x₀) y₀
  simp only [signMatrix_apply, Matrix.zero_apply] at hxy
  cases hb : f x₀ y₀ <;> simp [hb] at hxy

end IntroFacts

section Preliminaries

/-! ### Section 2: Information-Theoretic, Rank, and Protocol-Balancing Preliminaries -/

/-- **Proposition 5** (`prelim.tex`, lines 5–7, `fact:entropy-upper-bound`, inequality part): for
any random variable `A` on a finite type, `H(A) ≤ log₂ |supp(A)|`. -/
theorem prop5_entropy_le_logb_card_support {α : Type*} [Finite α] (p : PMF α) :
    entropy p ≤ Real.logb 2 (Nat.card p.support : ℝ) := by
  classical
  let := Fintype.ofFinite α
  have hcard : Nat.card p.support = #(p.support.toFinset) := by
    rw [Nat.card_eq_fintype_card, Set.toFinset_card]
  rw [hcard]
  exact entropy_le_logb_card_of_support_subset p fun _ ha ↦ Set.mem_toFinset.mpr ha

/-- **Proposition 5** (`prelim.tex`, lines 5–7, `fact:entropy-upper-bound`, equality part): when `A`
is uniformly distributed on a nonempty finite support `s`, `H(A) = log₂ |supp(A)| = log₂ |s|`. -/
theorem prop5_entropy_eq_logb_card_support_of_uniform {α : Type*} [Finite α]
    (s : Finset α) (hs : s.Nonempty) :
    entropy (uniformOfFinset s hs) =
      Real.logb 2 (Nat.card (uniformOfFinset s hs).support : ℝ) ∧
      entropy (uniformOfFinset s hs) = Real.logb 2 (#s : ℝ) := by
  classical
  let := Fintype.ofFinite α
  have hsupp : (uniformOfFinset s hs).support.toFinset = s := by
    ext a
    simp
  have hcard : Nat.card (uniformOfFinset s hs).support = #s := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, hsupp]
  rw [hcard, entropy_uniformOfFinset]
  exact ⟨rfl, rfl⟩

/-- **Entropy chain rule** (`prelim.tex`, lines 12–13): for any joint distribution of `(A, B)`,
`H(A, B) = H(A) + H(B | A)`. -/
theorem entropy_chain_rule {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) :
    entropy joint = entropy (joint.map Prod.fst) + conditionalEntropy joint := by
  rw [conditionalEntropy]
  ring

/-- **Lemma 6** (`prelim.tex`, lines 16–18, `lem:conditioning`, inequality part): for any jointly
distributed `(B, A)` (with `B` first so `conditionalEntropy joint = H(A | B)`),
`H(A | B) ≤ H(A)`. -/
theorem lemma6_conditionalEntropy_le_entropy {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (β × α)) :
    conditionalEntropy joint ≤ entropy (joint.map Prod.snd) :=
  conditionalEntropy_le_entropy_map_snd joint

/-- **Lemma 6** (`prelim.tex`, lines 16–18, `lem:conditioning`, independence equality): if `A` and
`B` are independent (`joint` is the product of its marginals), then `H(A | B) = H(A)`. -/
theorem lemma6_conditionalEntropy_eq_entropy_of_indep {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (β × α))
    (hindep : joint = (joint.map Prod.fst).bind fun b ↦ (joint.map Prod.snd).map (b, ·)) :
    conditionalEntropy joint = entropy (joint.map Prod.snd) := by
  have hsum := (entropy_eq_entropy_map_fst_add_entropy_map_snd_iff joint).mpr hindep
  rw [conditionalEntropy, hsum]
  ring

/-- **Proposition 7** (`prelim.tex`, lines 21–24, `fact:rank-subadd`): for any two `m × n` matrices
`A₁` and `A₂` over a field `K`, `rk(A₁ + A₂) ≤ rk(A₁) + rk(A₂)`. -/
theorem prop7_rank_add_le {m n K : Type*} [Fintype n] [Field K] (A₁ A₂ : Matrix m n K) :
    (A₁ + A₂).rank ≤ A₁.rank + A₂.rank :=
  Matrix.rank_add_le A₁ A₂

/-- **Lemma 8** (`prelim.tex`, lines 29–31, `lem:balancing`): every deterministic protocol `π` with
`ℓ = π.leafCount` leaves is equivalent to a deterministic protocol computing `π.run` of depth at
most `⌈2 log_{3/2} ℓ⌉`. -/
theorem lemma8_protocol_balancing {X Y Z : Type*} (π : Protocol X Y Z) :
    ∃ π' : Protocol X Y Z,
      π'.run = π.run ∧ π'.depth ≤ ⌈2 * Real.logb (3 / 2) (π.leafCount : ℝ)⌉₊ :=
  PaperLib.Communication.exists_balanced_protocol π

end Preliminaries

end Papers.arxiv_2407_01802
