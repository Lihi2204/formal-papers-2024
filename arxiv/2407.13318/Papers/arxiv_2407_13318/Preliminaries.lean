module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somnath Kumar, Kunal Dey, Vikas Srivastava,
   Sumit Kumar Debnath, Ashok Kumar Das, Shehzad Ashraf Chaudhry, "Isogeny-based Post-Quantum
   Proxy Signature for Internet of Things", arXiv:2407.13318, https://arxiv.org/abs/2407.13318.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Probability.RejectionSampling
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Montgomery
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries for `arXiv:2407.13318` (CSI-PS)

This module formalizes the mathematical preliminaries of Section "Preliminaries" of
Somnath Kumar, Kunal Dey, Vikas Srivastava, Sumit Kumar Debnath, Ashok Kumar Das, and
Shehzad Ashraf Chaudhry, *Isogeny-based Post-Quantum Proxy Signature for Internet of Things*
(`arXiv:2407.13318`, `main.tex:186-300`):

- Negligible functions (`main.tex:189-191`), bridged directly to `Cslib.Crypto.Negligible`.
- Hasse's theorem (`main.tex:195`), the CSIDH Montgomery base curve `E₀ : y² = x³ + x` over `𝔽_p`
  for primes `p ≡ 3 (mod 4)` (`main.tex:244-248`), its exact point count `|E₀(𝔽_p)| = p + 1`
  (zero Frobenius trace, supersingular over `𝔽_p`), its `j`-invariant `1728`, and prime-factor
  divisibility `lᵢ ∣ |E₀(𝔽_p)|`.
- Commutative free transitive CSIDH group actions (`CSIDHAction`, `main.tex:208, 244-253`), CSIDH
  Diffie–Hellman commutativity (`[a]([b] E₀) = [b]([a] E₀)`), and the Group Action Inverse Problem
  (Definition `\ref{GAIP}`, `main.tex:260-263`).
- Rejection sampling (`main.tex:256-258`), bridged directly to `Cslib.Probability.PMF.boxReject`
  with exact uniformity on `[-δ I, δ I]^n` and complete independence from the secret key and bit.
- SeaSign (`main.tex:264-295`): signing step, verification, correctness, and special-soundness GAIP
  extraction from contrasting transcripts.
-/

public section

namespace Papers.arxiv_2407_13318

open scoped NNReal ENNReal
open Cslib.Crypto Cslib.Probability

/-! ### Negligible Functions (`main.tex:189-191`) -/

/-- A function `ε : ℕ → ℝ≥0` is negligible (`main.tex:189-191`), directly reusing
`Cslib.Crypto.Negligible`. -/
public abbrev IsNegligible (ε : ℕ → ℝ≥0) : Prop :=
  Cslib.Crypto.Negligible ε

/-- Any negligible function is eventually bounded above by the reciprocal of every positive
polynomially bounded function (`main.tex:190`). -/
theorem isNegligible_eventually_le_inv_poly {ε : ℕ → ℝ≥0} (hε : IsNegligible ε)
    {p : ℕ → ℕ} (hp : Cslib.PolynomiallyBounded p) (hpos : ∀ n, 0 < p n) :
    ∀ᶠ n in Filter.atTop, (ε n : ℝ) ≤ 1 / (p n : ℝ) :=
  hε.eventually_le_inv_polynomial hp hpos

/-- The sum of three negligible functions is negligible (used in the hybrid argument at
`main.tex:623`). -/
theorem isNegligible_add_three {ε₁ ε₂ ε₃ : ℕ → ℝ≥0}
    (h₁ : IsNegligible ε₁) (h₂ : IsNegligible ε₂) (h₃ : IsNegligible ε₃) :
    IsNegligible (fun n ↦ ε₁ n + ε₂ n + ε₃ n) :=
  (h₁.add h₂).add h₃

/-- Any function eventually bounded below by a positive constant is not negligible. -/
theorem not_isNegligible_of_eventually_ge_const {ε : ℕ → ℝ≥0} {c : ℝ≥0} (hc : c ≠ 0)
    (hge : ∀ᶠ n in Filter.atTop, c ≤ ε n) : ¬ IsNegligible ε := by
  intro hε
  exact Cslib.Crypto.not_negligible_const hc (Cslib.Crypto.negligible_of_eventually_le hε hge)

/-! ### Elliptic Curves, Hasse Bound, and CSIDH Base Curve `E₀` (`main.tex:192-254`) -/

/-- Hasse's theorem over a prime field `𝔽_p` (`main.tex:195`), recalled from
`WeierstrassCurve.hasse_bound_zmod` in `CslibFrontier`: there exists an integer `t` (the trace of
Frobenius) such that `|E(𝔽_p)| = p + 1 - t` and `|t| ≤ 2√p`. -/
theorem hasse_bound_prime {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))
    [W.IsElliptic] :
    ∃ t : ℤ, (Nat.card W.toAffine.Point : ℤ) = (p : ℤ) + 1 - t ∧
      |(t : ℝ)| ≤ 2 * Real.sqrt p := by
  refine ⟨(p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ), by ring, ?_⟩
  have ⟨hlo, hhi⟩ := WeierstrassCurve.hasse_bound_zmod W
  rw [abs_le]
  push_cast
  constructor <;> linarith

private lemma zmod_two_ne_zero_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

/-- The CSIDH Montgomery curve `y² = x³ + e x² + x` over `𝔽_p` (`main.tex:210, 247`) when
`e² ≠ 4`. -/
def csidhMontgomeryCurve {p : ℕ} (e : ZMod p) (hdeg : e ^ 2 - 4 ≠ 0) :
    MontgomeryCurve (ZMod p) where
  A := e
  B := 1
  nondegenerate := by simpa using hdeg

/-- The CSIDH base curve `E₀ : y² = x³ + x` over `𝔽_p` (`main.tex:246, 366`), constructed as a
`MontgomeryCurve (ZMod p)` with `A = 0, B = 1` for any odd prime `p`. -/
def csidhBaseMontgomery {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : MontgomeryCurve (ZMod p) :=
  csidhMontgomeryCurve 0 <| by
    have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero_of_odd_prime hp
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    simpa using h4

/-- The Weierstrass model of the CSIDH base curve `E₀ : y² = x³ + x` over `𝔽_p`. -/
def csidhBaseCurve (p : ℕ) : WeierstrassCurve (ZMod p) :=
  WeierstrassCurve.ofCubic (0 : ZMod p) 1 0

/-- The Weierstrass model of `csidhBaseMontgomery` coincides with `csidhBaseCurve p`. -/
theorem csidhBaseMontgomery_toWeierstrass {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (csidhBaseMontgomery hp).toWeierstrass = csidhBaseCurve p := by
  rw [MontgomeryCurve.toWeierstrass_eq_quadraticTwist]
  change (WeierstrassCurve.ofCubic (0 : ZMod p) 1 0).quadraticTwist (1 : ZMod p)⁻¹ = _
  simp [csidhBaseCurve, WeierstrassCurve.quadraticTwist, WeierstrassCurve.ofCubic]

/-- Over `𝔽_p` for any odd prime `p`, `E₀ : y² = x³ + x` is a nonsingular elliptic curve
(`Δ = -64 ≠ 0`). -/
theorem csidhBaseCurve_isElliptic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (csidhBaseCurve p).IsElliptic := by
  rw [← csidhBaseMontgomery_toWeierstrass hp]
  exact (csidhBaseMontgomery hp).isElliptic_toWeierstrass (zmod_two_ne_zero_of_odd_prime hp)

/-- Whenever `E₀ : y² = x³ + x` over `𝔽_p` is elliptic (which holds for every odd prime `p` by
`csidhBaseCurve_isElliptic`), its `j`-invariant equals `1728` (`main.tex:198`). -/
theorem csidhBaseCurve_j_eq_1728 (p : ℕ) [Fact p.Prime] [(csidhBaseCurve p).IsElliptic] :
    (csidhBaseCurve p).j = 1728 := by
  have hΔ : (csidhBaseCurve p).Δ = -64 := by
    simp [csidhBaseCurve, WeierstrassCurve.ofCubic, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc4 : (csidhBaseCurve p).c₄ = -48 := by
    simp [csidhBaseCurve, WeierstrassCurve.ofCubic, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
    ring
  have h64 : (-64 : ZMod p) ≠ 0 := by
    rw [← hΔ]
    exact (csidhBaseCurve p).isUnit_Δ.ne_zero
  rw [WeierstrassCurve.j_eq, hΔ, hc4, inv_mul_eq_iff_eq_mul₀ h64]
  ring

private lemma cubicCharSum_zero_one_zero_eq_zero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    WeierstrassCurve.cubicCharSum (0 : ZMod p) 1 0 = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hring : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hneg1 : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hring, ZMod.card]
    have h4 : (p : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod, hp4]
      rfl
    rw [h4]
    rfl
  have hsym : WeierstrassCurve.cubicCharSum (0 : ZMod p) 1 0 =
      -WeierstrassCurve.cubicCharSum (0 : ZMod p) 1 0 := by
    unfold WeierstrassCurve.cubicCharSum
    rw [← Finset.sum_neg_distrib]
    refine Equiv.sum_comp (Equiv.neg (ZMod p)) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [WeierstrassCurve.eval_cubicPoly, WeierstrassCurve.eval_cubicPoly]
    have hodd : (-x) ^ 3 + 0 * (-x) ^ 2 + 1 * (-x) + 0 =
        (-1) * (x ^ 3 + 0 * x ^ 2 + 1 * x + 0) := by ring
    rw [Equiv.neg_apply, hodd, map_mul, hneg1]
    ring
  omega

/-- Over `𝔽_p` for any prime `p ≡ 3 (mod 4)`, the CSIDH base curve `E₀ : y² = x³ + x` has exact
point count `|E₀(𝔽_p)| = p + 1` (zero Frobenius trace, hence supersingular over `𝔽_p`;
`main.tex:246`). -/
theorem csidhBaseCurve_card_point {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    Nat.card (csidhBaseCurve p).toAffine.Point = p + 1 := by
  have hp2 : p ≠ 2 := by omega
  have : (csidhBaseCurve p).IsElliptic := csidhBaseCurve_isElliptic hp2
  have hring : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero_of_odd_prime hp2
  have hcnt := WeierstrassCurve.natCard_point_eq hring (csidhBaseCurve p)
  have hb2 : (csidhBaseCurve p).b₂ / 4 = 0 := by
    simp [csidhBaseCurve, WeierstrassCurve.ofCubic, WeierstrassCurve.b₂]
  have hb4 : (csidhBaseCurve p).b₄ / 2 = 1 := by
    simp [csidhBaseCurve, WeierstrassCurve.ofCubic, WeierstrassCurve.b₄, div_self h2]
  have hb6 : (csidhBaseCurve p).b₆ / 4 = 0 := by
    simp [csidhBaseCurve, WeierstrassCurve.ofCubic, WeierstrassCurve.b₆]
  rw [hb2, hb4, hb6, cubicCharSum_zero_one_zero_eq_zero hp4, ZMod.card, add_zero] at hcnt
  exact_mod_cast hcnt

/-- For any Montgomery curve `y² = x³ + e x² + x` over `𝔽_p` (`p` odd prime), `4` divides the
group order `|E(𝔽_p)|`, recalled from `MontgomeryCurve.four_dvd_natCard_point`. -/
theorem csidhMontgomeryCurve_four_dvd_card {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (e : ZMod p) (hdeg : e ^ 2 - 4 ≠ 0) :
    4 ∣ Nat.card (csidhMontgomeryCurve e hdeg).Point := by
  have hring : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  exact (csidhMontgomeryCurve e hdeg).four_dvd_natCard_point hring

/-- For a CSIDH prime `p = 4 * ∏ i, l i - 1` (`main.tex:246`), we have `p ≡ 3 (mod 4)` and every
factor `l i` divides `|E₀(𝔽_p)| = p + 1`. -/
theorem csidh_prime_mod_four_and_dvd_card {n : ℕ} (l : Fin n → ℕ)
    (hl : ∀ i, 0 < l i) {p : ℕ} [Fact p.Prime] (hp : p + 1 = 4 * ∏ i, l i) :
    p % 4 = 3 ∧ ∀ i, l i ∣ Nat.card (csidhBaseCurve p).toAffine.Point := by
  have hprod : 0 < ∏ i, l i := Finset.prod_pos fun i _ ↦ hl i
  have hmod : p % 4 = 3 := by omega
  refine ⟨hmod, fun i ↦ ?_⟩
  rw [csidhBaseCurve_card_point hmod, hp]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem l (Finset.mem_univ i)) 4

/-! ### CSIDH Commutative Group Action and GAIP (`main.tex:208, 244-263`) -/

/-- A commutative free transitive group action (torsor) of an ideal class group `G` on a set of
elliptic curves `E` with base curve `E₀` and ideal-generator exponent map `idealEval : ℤⁿ →+ G`
(`main.tex:208, 244-253`). -/
@[ext]
structure CSIDHAction (G E : Type*) [AddCommGroup G] (n : ℕ) where
  /-- The underlying additive action of the class group `G` on curves `E`. -/
  action : AddAction G E
  /-- Freeness of the class-group action (`main.tex:208`). -/
  free : ∀ (g₁ g₂ : G) (e : E), action.vadd g₁ e = action.vadd g₂ e → g₁ = g₂
  /-- Transitivity of the class-group action (`main.tex:208`). -/
  transitive : ∀ e₁ e₂ : E, ∃ g : G, action.vadd g e₁ = e₂
  /-- Distinguished starting curve `E₀` (`main.tex:246`). -/
  baseCurve : E
  /-- Group homomorphism sending an exponent vector `(a₁, …, aₙ) ∈ ℤⁿ` to the class-group element
  `[J₁^{a₁} ⋯ Jₙ^{aₙ}]` (`main.tex:246`). -/
  idealEval : (Fin n → ℤ) →+ G

namespace CSIDHAction

variable {G E : Type*} [AddCommGroup G] {n : ℕ}

/-- Action of a class-group element `g ∈ G` on a curve `e ∈ E`. -/
def vact (A : CSIDHAction G E n) (g : G) (e : E) : E :=
  A.action.vadd g e

theorem vact_eq (A : CSIDHAction G E n) (g : G) (e : E) :
    A.vact g e = A.action.vadd g e := by
  rfl

/-- Action `[a] e` of an exponent vector `a ∈ ℤⁿ` on a curve `e ∈ E` (`main.tex:249`). -/
def act (A : CSIDHAction G E n) (a : Fin n → ℤ) (e : E) : E :=
  A.vact (A.idealEval a) e

theorem act_eq_vact (A : CSIDHAction G E n) (a : Fin n → ℤ) (e : E) :
    A.act a e = A.vact (A.idealEval a) e := by
  rfl

theorem vact_injective (A : CSIDHAction G E n) {g₁ g₂ : G} {e : E}
    (h : A.vact g₁ e = A.vact g₂ e) : g₁ = g₂ := by
  exact A.free g₁ g₂ e h

theorem exists_vact (A : CSIDHAction G E n) (e₁ e₂ : E) : ∃ g : G, A.vact g e₁ = e₂ := by
  exact A.transitive e₁ e₂

theorem act_injective (A : CSIDHAction G E n) {a₁ a₂ : Fin n → ℤ} {e : E}
    (h : A.act a₁ e = A.act a₂ e) : A.idealEval a₁ = A.idealEval a₂ := by
  exact A.free (A.idealEval a₁) (A.idealEval a₂) e h

@[simp]
theorem vact_zero (A : CSIDHAction G E n) (e : E) : A.vact 0 e = e :=
  A.action.zero_vadd e

theorem vact_add (A : CSIDHAction G E n) (g₁ g₂ : G) (e : E) :
    A.vact (g₁ + g₂) e = A.vact g₁ (A.vact g₂ e) :=
  A.action.add_vadd g₁ g₂ e

theorem vact_comm (A : CSIDHAction G E n) (g₁ g₂ : G) (e : E) :
    A.vact g₁ (A.vact g₂ e) = A.vact g₂ (A.vact g₁ e) := by
  rw [← A.vact_add, add_comm, A.vact_add]

@[simp]
theorem act_zero (A : CSIDHAction G E n) (e : E) : A.act 0 e = e := by
  simp only [act, map_zero, vact_zero]

theorem act_add (A : CSIDHAction G E n) (a b : Fin n → ℤ) (e : E) :
    A.act (a + b) e = A.act a (A.act b e) := by
  simp only [act, map_add, vact_add]

/-- Commutativity of the CSIDH group action (`main.tex:252`):
`[a]([b] E₀) = [b]([a] E₀)`. -/
theorem csidh_commutativity (A : CSIDHAction G E n) (a b : Fin n → ℤ) :
    A.act a (A.act b A.baseCurve) = A.act b (A.act a A.baseCurve) := by
  rw [← A.act_add, add_comm, A.act_add]

/-- Free-action cancellation: `[v₁]([a] e) = [v₂] e` holds if and only if
`[v₂ - v₁] = [a]` in the class group `G`. -/
theorem act_eq_act_iff (A : CSIDHAction G E n) (v₁ v₂ a : Fin n → ℤ) (e : E) :
    A.act v₁ (A.act a e) = A.act v₂ e ↔ A.idealEval (v₂ - v₁) = A.idealEval a := by
  rw [← A.act_add]
  constructor
  · intro h
    have heq : A.idealEval (v₁ + a) = A.idealEval v₂ := A.free _ _ e h
    rw [map_add] at heq
    rw [map_sub]
    exact sub_eq_of_eq_add' heq.symm
  · intro h
    rw [act, act]
    congr 1
    rw [map_add]
    rw [map_sub] at h
    exact add_eq_of_eq_sub' h.symm

end CSIDHAction

/-- Definition `\ref{GAIP}` (`main.tex:260-263`): a class-group element `g ∈ G` solves the Group
Action Inverse Problem for `(E₁, E₂)` if `g • E₁ = E₂`. -/
def IsGAIPSolution {G E : Type*} [AddCommGroup G] {n : ℕ}
    (A : CSIDHAction G E n) (E₁ E₂ : E) (g : G) : Prop :=
  A.vact g E₁ = E₂

theorem isGAIPSolution_iff {G E : Type*} [AddCommGroup G] {n : ℕ}
    (A : CSIDHAction G E n) (E₁ E₂ : E) (g : G) :
    IsGAIPSolution A E₁ E₂ g ↔ A.vact g E₁ = E₂ := by
  rfl

/-- Because the class-group action is free and transitive (`main.tex:208`), every GAIP instance
`(E₁, E₂)` admits a unique solution in `G`. -/
theorem existsUnique_isGAIPSolution {G E : Type*} [AddCommGroup G] {n : ℕ}
    (A : CSIDHAction G E n) (E₁ E₂ : E) :
    ∃! g : G, IsGAIPSolution A E₁ E₂ g := by
  obtain ⟨g, hg⟩ := A.transitive E₁ E₂
  exact ⟨g, hg, fun g' hg' ↦ A.free g' g E₁ (hg'.trans hg.symm)⟩

/-- Probabilistic GAIP inversion game against a solver `solver : E → E → PMF G` on a random
secret key `a ∈ [-I₀, I₀]^n` (`main.tex:260-263`). -/
noncomputable def gaipGame {G E : Type*} [AddCommGroup G] [DecidableEq E] {n : ℕ}
    (A : CSIDHAction G E n) (I₀ : ℕ) (solver : E → E → PMF G) : PMF Bool :=
  (PMF.uniformOfFinset (intBox (Fin n) I₀) (intBox_nonempty I₀)).bind fun a ↦
    let target := A.act a A.baseCurve
    (solver A.baseCurve target).map fun g ↦ decide (A.vact g A.baseCurve = target)

/-! ### Rejection Sampling (`main.tex:256-258`) -/

/-- The rejection sampling procedure in Section "Rejection Sampling" (`main.tex:256-258`): given a
secret vector `a ∈ [-I, I]^n` and challenge bit `b`, sample `a' ∈ [-(δ + 1) I, (δ + 1) I]^n`
uniformly, set `γ = a' - a` if `b = true` and `γ = a'` otherwise, and accept iff
`γ ∈ [-δ I, δ I]^n`. -/
noncomputable def prelimRejectionSample (n I δ : ℕ) (a : Fin n → ℤ) (b : Bool) :
    PMF (Option (Fin n → ℤ)) :=
  (PMF.uniformOfFinset (intBox (Fin n) ((δ + 1) * I)) (intBox_nonempty _)).map fun a' ↦
    let γ := if b then a' - a else a'
    if γ ∈ intBox (Fin n) (δ * I) then some γ else none

private lemma neg_mem_intBox {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ℕ} {v : ι → ℤ}
    (hv : v ∈ intBox ι γ) : -v ∈ intBox ι γ := by
  simp only [mem_intBox, Pi.neg_apply, abs_neg] at hv ⊢
  exact hv

/-- The paper's rejection sampler coincides with `Cslib.Probability.PMF.boxReject`. -/
theorem prelimRejectionSample_eq_boxReject (n I δ : ℕ) (a : Fin n → ℤ) (b : Bool) :
    prelimRejectionSample n I δ a b =
      PMF.boxReject (Fin n) ((δ + 1) * I) I (if b then -a else 0) := by
  have hsub : (δ + 1) * I - I = δ * I := by
    rw [add_mul, one_mul, Nat.add_sub_cancel]
  unfold prelimRejectionSample PMF.boxReject PMF.shiftReject
  rw [hsub]
  congr 1 with a'
  cases b <;> simp [sub_eq_add_neg]

/-- **Rejection sampling uniformity (`main.tex:257`)**: for any `a ∈ [-I, I]^n` and bit `b`, every
accepted output `γ ∈ [-δ I, δ I]^n` is uniformly distributed on `[-δ I, δ I]^n`, with exact
acceptance probability `((2 δ I + 1) / (2 (δ + 1) I + 1)) ^ n`. -/
theorem prelimRejectionSample_apply_some {n I δ : ℕ} {a : Fin n → ℤ}
    (ha : a ∈ intBox (Fin n) I) (b : Bool) (γ : Fin n → ℤ) :
    prelimRejectionSample n I δ a b (some γ) =
      ((2 * (δ * I) + 1 : ℕ) / (2 * ((δ + 1) * I) + 1 : ℝ≥0∞)) ^ n *
        PMF.uniformOfFinset (intBox (Fin n) (δ * I)) (intBox_nonempty _) γ := by
  have hle : I ≤ (δ + 1) * I := Nat.le_mul_of_pos_left I (Nat.succ_pos δ)
  have hsub : (δ + 1) * I - I = δ * I := by rw [add_mul, one_mul, Nat.add_sub_cancel]
  have hv : (if b then -a else 0) ∈ intBox (Fin n) I := by
    cases b
    · exact zero_mem_intBox I
    · exact neg_mem_intBox ha
  rw [prelimRejectionSample_eq_boxReject, PMF.boxReject_apply_some hle hv γ, hsub, Fintype.card_fin]
  push_cast
  rfl

/-- **Rejection sampling key-independence (`main.tex:257`)**: the output distribution is completely
independent of both the secret key `a ∈ [-I, I]^n` and the challenge bit `b`. -/
theorem prelimRejectionSample_independent {n I δ : ℕ} {a₁ a₂ : Fin n → ℤ}
    (h₁ : a₁ ∈ intBox (Fin n) I) (h₂ : a₂ ∈ intBox (Fin n) I) (b₁ b₂ : Bool) :
    prelimRejectionSample n I δ a₁ b₁ = prelimRejectionSample n I δ a₂ b₂ := by
  have hle : I ≤ (δ + 1) * I := Nat.le_mul_of_pos_left I (Nat.succ_pos δ)
  have hv₁ : (if b₁ then -a₁ else 0) ∈ intBox (Fin n) I := by
    cases b₁
    · exact zero_mem_intBox I
    · exact neg_mem_intBox h₁
  have hv₂ : (if b₂ then -a₂ else 0) ∈ intBox (Fin n) I := by
    cases b₂
    · exact zero_mem_intBox I
    · exact neg_mem_intBox h₂
  rw [prelimRejectionSample_eq_boxReject, prelimRejectionSample_eq_boxReject]
  exact PMF.boxReject_eq hle hv₁ hv₂

/-! ### SeaSign Preliminaries (`main.tex:264-295`) -/

/-- One signing step of SeaSign (`main.tex:272-278`): given secret key `a`, random commitments
`x : Fin t → Fin n → ℤ`, hash function `H`, and message `m`, produce `(z, r)` if every response
`z k` lies in `[-I₁, I₁]^n`, and `none` (abort) otherwise. -/
def seaSignStep {G E M : Type*} [AddCommGroup G] {n t : ℕ}
    (A : CSIDHAction G E n) (I₁ : ℕ)
    (H : (Fin t → E) → M → (Fin t → Bool))
    (a : Fin n → ℤ) (m : M) (x : Fin t → Fin n → ℤ) :
    Option ((Fin t → Fin n → ℤ) × (Fin t → Bool)) :=
  let X : Fin t → E := fun k ↦ A.act (x k) A.baseCurve
  let r : Fin t → Bool := H X m
  let z : Fin t → Fin n → ℤ := fun k ↦ if r k then x k - a else x k
  if ∀ k, z k ∈ intBox (Fin n) I₁ then some (z, r) else none

/-- Verification procedure of SeaSign (`main.tex:280-294`). -/
def seaSignVerify {G E M : Type*} [AddCommGroup G] {n t : ℕ}
    (A : CSIDHAction G E n)
    (H : (Fin t → E) → M → (Fin t → Bool))
    (pk : E) (m : M) (sig : (Fin t → Fin n → ℤ) × (Fin t → Bool)) : Bool :=
  let X' : Fin t → E := fun k ↦ if sig.2 k then A.act (sig.1 k) pk else A.act (sig.1 k) A.baseCurve
  decide (H X' m = sig.2)

/-- Correctness of SeaSign (`main.tex:264-295`): every non-aborting signature produced by
`seaSignStep` verifies under `pk = [a] E₀`. -/
theorem seaSign_correct {G E M : Type*} [AddCommGroup G] {n t : ℕ}
    (A : CSIDHAction G E n) (I₁ : ℕ)
    (H : (Fin t → E) → M → (Fin t → Bool))
    (a : Fin n → ℤ) (m : M) (x : Fin t → Fin n → ℤ)
    {sig : (Fin t → Fin n → ℤ) × (Fin t → Bool)}
    (hsig : seaSignStep A I₁ H a m x = some sig) :
    seaSignVerify A H (A.act a A.baseCurve) m sig = true := by
  unfold seaSignStep at hsig
  dsimp only at hsig
  split_ifs at hsig with hbox
  cases hsig
  unfold seaSignVerify
  rw [decide_eq_true_eq]
  congr 1
  funext k
  cases hbit : H (fun k ↦ A.act (x k) A.baseCurve) m k
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
  · simp only [hbit, ↓reduceIte, ← A.act_add, sub_add_cancel]

/-- Special soundness of SeaSign: two valid transcripts `(z₁, r₁)` and `(z₂, r₂)` with the same
commitment vector `X` and `r₁ k = false`, `r₂ k = true` extract an exact GAIP solution for
`(E₀, pk)`. -/
theorem seaSign_extract_gaip {G E : Type*} [AddCommGroup G] {n t : ℕ}
    (A : CSIDHAction G E n) (pk : E) (X : Fin t → E)
    {z₁ z₂ : Fin t → Fin n → ℤ} {r₁ r₂ : Fin t → Bool} {k : Fin t}
    (h₁ : (if r₁ k then A.act (z₁ k) pk else A.act (z₁ k) A.baseCurve) = X k)
    (h₂ : (if r₂ k then A.act (z₂ k) pk else A.act (z₂ k) A.baseCurve) = X k)
    (hr₁ : r₁ k = false) (hr₂ : r₂ k = true) :
    IsGAIPSolution A A.baseCurve pk (A.idealEval (z₁ k - z₂ k)) := by
  simp only [hr₁, Bool.false_eq_true, ↓reduceIte] at h₁
  simp only [hr₂, ↓reduceIte] at h₂
  obtain ⟨g, rfl⟩ := A.transitive A.baseCurve pk
  unfold IsGAIPSolution
  have heq : A.vact (A.idealEval (z₂ k) + g) A.baseCurve =
      A.vact (A.idealEval (z₁ k)) A.baseCurve := by
    rw [A.vact_add]
    exact h₂.trans h₁.symm
  have hg : A.idealEval (z₂ k) + g = A.idealEval (z₁ k) := A.free _ _ _ heq
  have hsub : A.idealEval (z₁ k - z₂ k) = g := by
    rw [map_sub]
    exact sub_eq_of_eq_add' hg.symm
  rw [hsub]
  rfl

end Papers.arxiv_2407_13318
