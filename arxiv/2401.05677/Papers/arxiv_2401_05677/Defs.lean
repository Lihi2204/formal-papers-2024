module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_1$", arXiv:2401.05677v1, https://arxiv.org/abs/2401.05677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import PaperLib.Analysis.SpecialFunctions.Appell
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Appell
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.DiscreteEuler
public import PaperLib.Analysis.SpecialFunctions.Racah

/-!
# Definitions and Preliminaries for Discrete Appell Functions

Core definitions, Pochhammer identities, difference and differential operators, and finite-sum
reductions for the two discrete analogues of Appell's hypergeometric function $F_1$.

## Main declarations

- `pochhammer`, `NonNegPole`: rising factorial `(ascPochhammer ℂ n).eval u` and non-pole predicate,
  with identities `pochhammer_eq_Gamma_div`, `pochhammer_add`, `pochhammer_add_comm`,
  `pochhammer_reflect`, `pochhammer_neg_nat`, `pochhammer_sub`, `pochhammer_mul_eq_prod`, and
  `pochhammer_neg_mul_eq_prod`.
- `appellF3`, `discreteHypergeom`: paper-local special functions complementing the canonical
  upstream carriers `ordinaryHypergeometric`, `Hypergeometric.generalized`,
  `Hypergeometric.appellF1`, `Hypergeometric.appellF2`, `Hypergeometric.appellF4`, and
  `Hypergeometric.kampeDeFeriet`.
- `discreteAppell1`, `discreteAppell2`: the discrete Appell functions $\mathcal{F}_1^{(1)}$ and
  $\mathcal{F}_1^{(2)}$, together with their discrete Humbert degenerations
  `discreteHumbert1Phi1`–`discreteHumbert1Phi3` and `discreteHumbert2Phi1`–`discreteHumbert2Phi3`.
- `eulerOp`, `thetaX`, `phiY`, `thetaT1`, `thetaT2`, `rhoT1`, `rhoT2`, `opThetaPhi`, `opTheta`,
  `opPhi`, `opDisc12`, `opDisc1`, `opDisc2`, `opDiscT`: continuous and discrete Euler/shift
  operators built on `_root_.fwdDiff 1`, `DiscreteDiff.backShift 1`, and
  `DiscreteDiff.discreteTheta`.
- `discreteAppell1_eq_finset_sum`, `discreteAppell2_eq_finset_sum`, and negative-integer
  termination reductions.

## Source correspondence

Corresponds to Ravi Dwivedi and Vivek Sahai, *On the discrete analogues of Appell function $F_1$*
(`arXiv:2401.05677v1`), `main.tex`:
- Section 2 (`main.tex:55–133`): Gamma/Beta (`main.tex:58–66`), Gauss ${}_2F_1$ (eq. (2.4),
  `main.tex:70–73`, via `ordinaryHypergeometric`), Pochhammer identities eqs. (2.5)–(2.10)
  (`main.tex:76–88`), generalized ${}_pF_q$ (`main.tex:92–95`, via `Hypergeometric.generalized`),
  Appell $F_1, F_2, F_3, F_4$ (`main.tex:99–102`), Kampé de Fériet (eq. (2.16),
  `main.tex:106–110`, via `Hypergeometric.kampeDeFeriet`), discrete hypergeometric
  ${}_p\mathcal{F}_q$ (`main.tex:123–126`), and multiplication identity eq. (2.19)
  (`main.tex:130`).
- Section 3 (`main.tex:137–145`, `main.tex:209`, `main.tex:397–406`): $\mathcal{F}_1^{(1)}$
  (eq. (3.1)), $\mathcal{F}_1^{(2)}$ (eq. (3.2)), operators $\Delta_t, \rho_t, \Theta_t$,
  and discrete Humbert functions $\phi_1^{(1)}, \phi_2^{(1)}, \phi_3^{(1)}$.
- Section 4 (`main.tex:424`): differential operators $\theta, \phi$.
- Section 7 (`main.tex:774–778`): discrete Humbert functions $\phi_1^{(2)}, \phi_2^{(2)},
  \phi_3^{(2)}$.

## Formalization notes

Convergence domains for the terminating discrete series are documented in
`Papers/arxiv_2401_05677/README.md` (`## Formalization Notes`, item 1).
-/

open scoped BigOperators
open Polynomial

namespace Papers.arxiv_2401_05677

public section

/-! ### Pochhammer symbol and algebraic identities -/

/-- The rising factorial (Pochhammer symbol) `(u)_n = u (u + 1) ⋯ (u + n - 1)` on `ℂ`,
defined via Mathlib's `ascPochhammer`. -/
noncomputable def pochhammer (u : ℂ) (n : ℕ) : ℂ :=
  (ascPochhammer ℂ n).eval u

/-- Standing non-pole condition `c ≠ 0, -1, -2, …` ensuring `(c)_n ≠ 0` for every `n : ℕ`. -/
def NonNegPole (c : ℂ) : Prop :=
  ∀ n : ℕ, c + (n : ℂ) ≠ 0

lemma nonNegPole_of_re_ne_neg_nat {c : ℂ} (hc : ∀ n : ℕ, c.re ≠ -(n : ℝ)) : NonNegPole c := by
  intro n h
  have hre : (c + (n : ℂ)).re = 0 := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re] at hre
  exact hc n (by linarith)

lemma nonNegPole_of_re_pos {c : ℂ} (hc : 0 < c.re) : NonNegPole c :=
  nonNegPole_of_re_ne_neg_nat fun n => by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

lemma nonNegPole_add_nat {c : ℂ} (hc : NonNegPole c) (k : ℕ) : NonNegPole (c + k) := by
  intro n
  have := hc (k + n)
  push_cast at this
  rwa [add_assoc]

lemma nonNegPole_ne_neg_nat {c : ℂ} (hc : NonNegPole c) (n : ℕ) : c ≠ -(n : ℂ) := by
  intro h
  exact hc n (by rw [h]; ring)

@[simp]
lemma pochhammer_zero (u : ℂ) : pochhammer u 0 = 1 := by
  simp [pochhammer]

@[simp]
lemma pochhammer_one (u : ℂ) : pochhammer u 1 = u := by
  simp [pochhammer]

lemma pochhammer_succ_right (u : ℂ) (n : ℕ) :
    pochhammer u (n + 1) = pochhammer u n * (u + n) := by
  simp [pochhammer, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add]

lemma pochhammer_succ_left (u : ℂ) (n : ℕ) :
    pochhammer u (n + 1) = u * pochhammer (u + 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammer_succ_right, ih, pochhammer_succ_right]
    push_cast
    ring

/-- Product form `(u)_n = ∏_{j=0}^{n-1} (u + j)`. -/
lemma pochhammer_eq_prod_range (u : ℂ) (n : ℕ) :
    pochhammer u n = ∏ j ∈ Finset.range n, (u + (j : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammer_succ_right, ih, Finset.prod_range_succ]

/-- Additive splitting identity `(u)_{k + l} = (u)_k (u + k)_l`. -/
theorem pochhammer_add (u : ℂ) (k l : ℕ) :
    pochhammer u (k + l) = pochhammer u k * pochhammer (u + k) l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← add_assoc, pochhammer_succ_right, ih, pochhammer_succ_right, mul_assoc]
    push_cast
    ring

/-- Commuted additive splitting identity `(u)_{k + l} = (u)_l (u + l)_k`. -/
theorem pochhammer_add_comm (u : ℂ) (k l : ℕ) :
    pochhammer u (k + l) = pochhammer u l * pochhammer (u + l) k := by
  rw [add_comm, pochhammer_add]

/-- Reflection identity `(u)_k = (-1)^k (1 - u - k)_k`. -/
theorem pochhammer_reflect (u : ℂ) (k : ℕ) :
    pochhammer u k = (-1 : ℂ) ^ k * pochhammer (1 - u - k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pochhammer_succ_right, ih]
    have h1 : 1 - u - ((k + 1 : ℕ) : ℂ) + 1 = 1 - u - (k : ℂ) := by push_cast; ring
    rw [pochhammer_succ_left (1 - u - ((k + 1 : ℕ) : ℂ)) k, h1]
    have h2 : (-1 : ℂ) * (1 - u - ((k + 1 : ℕ) : ℂ)) = u + (k : ℂ) := by push_cast; ring
    rw [pow_succ]
    calc
      (-1 : ℂ) ^ k * pochhammer (1 - u - (k : ℂ)) k * (u + (k : ℂ))
          = (-1 : ℂ) ^ k * (-1 : ℂ) * (1 - u - ((k + 1 : ℕ) : ℂ)) *
              pochhammer (1 - u - (k : ℂ)) k := by
            rw [← h2]; ring
      _ = (-1 : ℂ) ^ k * (-1 : ℂ) *
            ((1 - u - ((k + 1 : ℕ) : ℂ)) * pochhammer (1 - u - (k : ℂ)) k) := by ring

/-- Negative-integer evaluation `(-k)_l = (-1)^l k! / (k - l)!` for `l ≤ k`. -/
theorem pochhammer_neg_nat {k l : ℕ} (hlk : l ≤ k) :
    pochhammer (-(k : ℂ)) l = (-1 : ℂ) ^ l * (k.factorial : ℂ) / ((k - l).factorial : ℂ) := by
  induction l with
  | zero =>
    simp [Nat.factorial_ne_zero]
  | succ l ih =>
    have hle : l ≤ k := Nat.le_of_succ_le hlk
    have hpos : 0 < k - l := Nat.sub_pos_of_lt hlk
    have hsub : k - l = (k - (l + 1)) + 1 := by omega
    rw [pochhammer_succ_right, ih hle]
    have hfac : ((k - l).factorial : ℂ) = ((k - l : ℕ) : ℂ) * ((k - (l + 1)).factorial : ℂ) := by
      conv_lhs => rw [hsub]
      rw [Nat.factorial_succ, Nat.cast_mul, ← hsub]
    have hne1 : ((k - (l + 1)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((k - l : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    have hdiff : -(k : ℂ) + (l : ℂ) = -((k - l : ℕ) : ℂ) := by
      rw [Nat.cast_sub hle]; ring
    rw [hfac, hdiff, pow_succ]
    field_simp [hne1, hne2]

/-- Difference-index identity `(u)_{k - l} = (-1)^l (u)_k / (1 - u - k)_l` for `l ≤ k`. -/
theorem pochhammer_sub (u : ℂ) {k l : ℕ} (hlk : l ≤ k)
    (hne : pochhammer (1 - u - k) l ≠ 0) :
    pochhammer u (k - l) = (-1 : ℂ) ^ l * pochhammer u k / pochhammer (1 - u - k) l := by
  have hk : k - l + l = k := Nat.sub_add_cancel hlk
  have h1 : pochhammer u k = pochhammer u (k - l) * pochhammer (u + ((k - l : ℕ) : ℂ)) l := by
    conv_lhs => rw [← hk]
    exact pochhammer_add u (k - l) l
  have h2 : pochhammer (u + ((k - l : ℕ) : ℂ)) l = (-1 : ℂ) ^ l * pochhammer (1 - u - k) l := by
    rw [pochhammer_reflect (u + ((k - l : ℕ) : ℂ)) l]
    congr 2
    rw [Nat.cast_sub hlk]
    ring
  rw [h1, h2]
  have hsq : ((-1 : ℂ) ^ l) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp [hne]
  rw [hsq, mul_one]

/-- Gamma ratio identity `(u)_k = Γ(u + k) / Γ(u)` when `u ∉ -ℕ`. -/
theorem pochhammer_eq_Gamma_div {u : ℂ} (hu : NonNegPole u) (k : ℕ) :
    pochhammer u k = Complex.Gamma (u + k) / Complex.Gamma u := by
  have hΓ : Complex.Gamma u ≠ 0 := Complex.Gamma_ne_zero (nonNegPole_ne_neg_nat hu)
  induction k with
  | zero => simp [hΓ]
  | succ k ih =>
    rw [pochhammer_succ_right, ih]
    have hadd : u + ((k + 1 : ℕ) : ℂ) = (u + (k : ℂ)) + 1 := by push_cast; ring
    rw [hadd, Complex.Gamma_add_one (u + (k : ℂ)) (hu k)]
    field_simp [hΓ]

/-- `(c)_n ≠ 0` whenever `c ∉ -ℕ`. -/
lemma pochhammer_ne_zero {c : ℂ} (hc : NonNegPole c) (n : ℕ) : pochhammer c n ≠ 0 := by
  rw [pochhammer_eq_prod_range]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => hc j

/-- `(-N)_m = 0` for `N < m`. -/
lemma pochhammer_neg_nat_eq_zero {N m : ℕ} (h : N < m) : pochhammer (-(N : ℂ)) m = 0 := by
  rw [pochhammer_eq_prod_range]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (by ring)

/-- `(1)_n = n!`. -/
@[simp]
lemma pochhammer_one_left (n : ℕ) : pochhammer 1 n = (n.factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammer_succ_right, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

/-- Multiplication formula `(u)_{m k} = k^{m k} ∏_{i = 0}^{k - 1} ((u + i) / k)_m` for `k ≥ 1`. -/
theorem pochhammer_mul_eq_prod (u : ℂ) (m : ℕ) {k : ℕ} (hk : 0 < k) :
    pochhammer u (m * k) =
      (k : ℂ) ^ (m * k) * ∏ i ∈ Finset.range k, pochhammer ((u + (i : ℂ)) / (k : ℂ)) m := by
  rw [pochhammer, Hypergeometric.ascPochhammer_eval_mul_nat (Nat.ne_of_gt hk) m u]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ => pochhammer ((u + (i : ℂ)) / (k : ℂ)) m) k]
  rfl

/-- Multiplication formula with negated parameter:
`(-t)_{m k} = k^{m k} ∏_{i = 0}^{k - 1} ((-t + i) / k)_m` for `k ≥ 1`. -/
theorem pochhammer_neg_mul_eq_prod (t : ℂ) (m : ℕ) {k : ℕ} (hk : 0 < k) :
    pochhammer (-t) (m * k) =
      (k : ℂ) ^ (m * k) * ∏ i ∈ Finset.range k, pochhammer ((-t + (i : ℂ)) / (k : ℂ)) m :=
  pochhammer_mul_eq_prod (-t) m hk

/-! ### Paper-local special functions -/

/-- Classical Appell function `F_3(u, u', v, v'; w; x, y)`. -/
noncomputable def appellF3 (u u' v v' w x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,
    pochhammer u p.1 * pochhammer u' p.2 * pochhammer v p.1 * pochhammer v' p.2 /
      (pochhammer w (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
      x ^ p.1 * y ^ p.2

/-- Generalized discrete hypergeometric function `{}_p\mathcal{F}_q(u; v; t, k, z)`. -/
noncomputable def discreteHypergeom (u v : List ℂ) (t : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ,
    (u.map (fun α => pochhammer α m)).prod /
      (v.map (fun β => pochhammer β m)).prod *
      ((-1 : ℂ) ^ (m * k) * pochhammer (-t) (m * k) * z ^ m / (m.factorial : ℂ))

/-! ### Discrete Appell and discrete Humbert functions -/

/-- The `(m, n)`-th term of the first discrete Appell function `\mathcal{F}_1^{(1)}`. -/
noncomputable def discreteAppell1Term (a b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ)
    (p : ℕ × ℕ) : ℂ :=
  pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
    (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
    pochhammer (-t₁) (p.1 * k₁) * pochhammer (-t₂) (p.2 * k₂) /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
    x ^ p.1 * y ^ p.2

/-- First discrete analogue of Appell function `F_1`:
`\mathcal{F}_1^{(1)}(a, b_1, b_2; c; t_1, t_2, k_1, k_2, x, y)`. -/
noncomputable def discreteAppell1 (a b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteAppell1Term a b₁ b₂ c t₁ t₂ k₁ k₂ x y p

/-- The `(m, n)`-th term of the second discrete Appell function `\mathcal{F}_1^{(2)}`. -/
noncomputable def discreteAppell2Term (a b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
    (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-t) ((p.1 + p.2) * k) /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
    x ^ p.1 * y ^ p.2

/-- Second discrete analogue of Appell function `F_1`:
`\mathcal{F}_1^{(2)}(a, b_1, b_2; c; t, k, x, y)`. -/
noncomputable def discreteAppell2 (a b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteAppell2Term a b₁ b₂ c t k x y p

/-- First discrete Humbert function `\phi_1^{(1)}`. -/
noncomputable def discreteHumbert1Phi1 (a b₁ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,
    pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 *
      (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
      pochhammer (-t₁) (p.1 * k₁) * pochhammer (-t₂) (p.2 * k₂) /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
      x ^ p.1 * y ^ p.2

/-- First discrete Humbert function `\phi_2^{(1)}`. -/
noncomputable def discreteHumbert1Phi2 (b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,
    pochhammer b₁ p.1 * pochhammer b₂ p.2 *
      (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
      pochhammer (-t₁) (p.1 * k₁) * pochhammer (-t₂) (p.2 * k₂) /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
      x ^ p.1 * y ^ p.2

/-- First discrete Humbert function `\phi_3^{(1)}`. -/
noncomputable def discreteHumbert1Phi3 (b₁ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,
    pochhammer b₁ p.1 *
      (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
      pochhammer (-t₁) (p.1 * k₁) * pochhammer (-t₂) (p.2 * k₂) /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
      x ^ p.1 * y ^ p.2

/-- Second discrete Humbert function `\phi_1^{(2)}`. -/
noncomputable def discreteHumbert2Phi1 (a b₁ c t : ℂ) (k : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,
    pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 *
      (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-t) ((p.1 + p.2) * k) /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
      x ^ p.1 * y ^ p.2

/-- Second discrete Humbert function `\phi_2^{(2)}`. -/
noncomputable def discreteHumbert2Phi2 (b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,
    pochhammer b₁ p.1 * pochhammer b₂ p.2 *
      (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-t) ((p.1 + p.2) * k) /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
      x ^ p.1 * y ^ p.2

/-- Second discrete Humbert function `\phi_3^{(2)}`. -/
noncomputable def discreteHumbert2Phi3 (b₁ c t : ℂ) (k : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,
    pochhammer b₁ p.1 *
      (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-t) ((p.1 + p.2) * k) /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
      x ^ p.1 * y ^ p.2

/-! ### Difference and differential operators -/

/-- Continuous Euler differential operator `\theta f(x) = x f'(x)`. -/
noncomputable def eulerOp (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  x * deriv f x

/-- Partial Euler operator `\theta = x \partial/\partial x` on bivariate functions. -/
noncomputable def thetaX (F : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  x * deriv (fun u => F u y) x

/-- Partial Euler operator `\phi = y \partial/\partial y` on bivariate functions. -/
noncomputable def phiY (F : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  y * deriv (fun v => F x v) y

/-- Discrete Euler operator `\Theta_{t_1}` on the first discrete variable, built on
`DiscreteDiff.discreteTheta`. -/
def thetaT1 (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) : ℂ :=
  DiscreteDiff.discreteTheta (fun s => G s t₂) t₁

/-- Discrete Euler operator `\Theta_{t_2}` on the second discrete variable, built on
`DiscreteDiff.discreteTheta`. -/
def thetaT2 (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) : ℂ :=
  DiscreteDiff.discreteTheta (fun s => G t₁ s) t₂

/-- Iterated backward shift `\rho_{t_1}^k` on the first discrete variable, built on
`DiscreteDiff.backShift 1`. -/
def rhoT1 (k : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) : ℂ :=
  (DiscreteDiff.backShift (1 : ℂ))^[k] (fun s => G s t₂) t₁

/-- Iterated backward shift `\rho_{t_2}^k` on the second discrete variable, built on
`DiscreteDiff.backShift 1`. -/
def rhoT2 (k : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) : ℂ :=
  (DiscreteDiff.backShift (1 : ℂ))^[k] (fun s => G t₁ s) t₂

/-- First-order differential operator `(\alpha + \theta + \phi)`. -/
noncomputable def opThetaPhi (α : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  α * F x y + thetaX F x y + phiY F x y

/-- First-order differential operator `(\alpha + \theta)`. -/
noncomputable def opTheta (α : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  α * F x y + thetaX F x y

/-- First-order differential operator `(\alpha + \phi)`. -/
noncomputable def opPhi (α : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  α * F x y + phiY F x y

/-- First-order difference operator `(\alpha + k_1^{-1}\Theta_{t_1} + k_2^{-1}\Theta_{t_2})`. -/
noncomputable def opDisc12 (k₁ k₂ : ℕ) (α : ℂ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) : ℂ :=
  α * G t₁ t₂ + (1 / (k₁ : ℂ)) * thetaT1 G t₁ t₂ + (1 / (k₂ : ℂ)) * thetaT2 G t₁ t₂

/-- First-order difference operator `(\alpha + k_1^{-1}\Theta_{t_1})`. -/
noncomputable def opDisc1 (k₁ : ℕ) (α : ℂ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) : ℂ :=
  α * G t₁ t₂ + (1 / (k₁ : ℂ)) * thetaT1 G t₁ t₂

/-- First-order difference operator `(\alpha + k_2^{-1}\Theta_{t_2})`. -/
noncomputable def opDisc2 (k₂ : ℕ) (α : ℂ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) : ℂ :=
  α * G t₁ t₂ + (1 / (k₂ : ℂ)) * thetaT2 G t₁ t₂

/-- First-order difference operator `(\alpha + k^{-1}\Theta_t)` on a single discrete variable,
built on `DiscreteDiff.discreteTheta`. -/
noncomputable def opDiscT (k : ℕ) (α : ℂ) (G : ℂ → ℂ) (t : ℂ) : ℂ :=
  α * G t + (1 / (k : ℂ)) * DiscreteDiff.discreteTheta G t

@[simp]
lemma backShift_one_iterate (f : ℂ → ℂ) (k : ℕ) (t : ℂ) :
    (DiscreteDiff.backShift (1 : ℂ))^[k] f t = f (t - (k : ℂ)) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', DiscreteDiff.backShift_apply, ih]
    push_cast
    ring_nf

@[simp]
lemma eulerOp_apply (f : ℂ → ℂ) (x : ℂ) : eulerOp f x = x * deriv f x := by rfl

@[simp]
lemma thetaX_apply (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    thetaX F x y = x * deriv (fun u => F u y) x := by rfl

@[simp]
lemma phiY_apply (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    phiY F x y = y * deriv (fun v => F x v) y := by rfl

@[simp]
lemma thetaT1_apply (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    thetaT1 G t₁ t₂ = DiscreteDiff.discreteTheta (fun s => G s t₂) t₁ := by rfl

@[simp]
lemma thetaT2_apply (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    thetaT2 G t₁ t₂ = DiscreteDiff.discreteTheta (fun s => G t₁ s) t₂ := by rfl

@[simp]
lemma rhoT1_apply (k : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    rhoT1 k G t₁ t₂ = G (t₁ - (k : ℂ)) t₂ := by
  simp [rhoT1]

@[simp]
lemma rhoT2_apply (k : ℕ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    rhoT2 k G t₁ t₂ = G t₁ (t₂ - (k : ℂ)) := by
  simp [rhoT2]

@[simp]
lemma opThetaPhi_apply (α : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    opThetaPhi α F x y = α * F x y + thetaX F x y + phiY F x y := by rfl

@[simp]
lemma opTheta_apply (α : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    opTheta α F x y = α * F x y + thetaX F x y := by rfl

@[simp]
lemma opPhi_apply (α : ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ) :
    opPhi α F x y = α * F x y + phiY F x y := by rfl

@[simp]
lemma opDisc12_apply (k₁ k₂ : ℕ) (α : ℂ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    opDisc12 k₁ k₂ α G t₁ t₂ =
      α * G t₁ t₂ + (1 / (k₁ : ℂ)) * thetaT1 G t₁ t₂ + (1 / (k₂ : ℂ)) * thetaT2 G t₁ t₂ := by
  rfl

@[simp]
lemma opDisc1_apply (k₁ : ℕ) (α : ℂ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    opDisc1 k₁ α G t₁ t₂ = α * G t₁ t₂ + (1 / (k₁ : ℂ)) * thetaT1 G t₁ t₂ := by rfl

@[simp]
lemma opDisc2_apply (k₂ : ℕ) (α : ℂ) (G : ℂ → ℂ → ℂ) (t₁ t₂ : ℂ) :
    opDisc2 k₂ α G t₁ t₂ = α * G t₁ t₂ + (1 / (k₂ : ℂ)) * thetaT2 G t₁ t₂ := by rfl

@[simp]
lemma opDiscT_apply (k : ℕ) (α : ℂ) (G : ℂ → ℂ) (t : ℂ) :
    opDiscT k α G t = α * G t + (1 / (k : ℂ)) * DiscreteDiff.discreteTheta G t := by rfl

lemma discreteHypergeom_def (u v : List ℂ) (t : ℂ) (k : ℕ) (z : ℂ) :
    discreteHypergeom u v t k z =
      ∑' m : ℕ,
        (u.map (fun α => pochhammer α m)).prod /
          (v.map (fun β => pochhammer β m)).prod *
          ((-1 : ℂ) ^ (m * k) * pochhammer (-t) (m * k) * z ^ m / (m.factorial : ℂ)) := by rfl

lemma discreteAppell1_def (a b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppell1 a b₁ b₂ c t₁ t₂ k₁ k₂ x y =
      ∑' p : ℕ × ℕ, discreteAppell1Term a b₁ b₂ c t₁ t₂ k₁ k₂ x y p := by rfl

lemma discreteAppell2_def (a b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppell2 a b₁ b₂ c t k x y =
      ∑' p : ℕ × ℕ, discreteAppell2Term a b₁ b₂ c t k x y p := by rfl

lemma discreteAppell1Term_def (a b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteAppell1Term a b₁ b₂ c t₁ t₂ k₁ k₂ x y p =
      pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
        (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
        pochhammer (-t₁) (p.1 * k₁) * pochhammer (-t₂) (p.2 * k₂) /
        (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
        x ^ p.1 * y ^ p.2 := by rfl

lemma discreteAppell2Term_def (a b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteAppell2Term a b₁ b₂ c t k x y p =
      pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
        (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-t) ((p.1 + p.2) * k) /
        (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
        x ^ p.1 * y ^ p.2 := by rfl

lemma discreteHumbert1Phi1_def (a b₁ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteHumbert1Phi1 a b₁ c t₁ t₂ k₁ k₂ x y =
      ∑' p : ℕ × ℕ,
        pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 *
          (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
          pochhammer (-t₁) (p.1 * k₁) * pochhammer (-t₂) (p.2 * k₂) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 := by rfl

lemma discreteHumbert1Phi2_def (b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteHumbert1Phi2 b₁ b₂ c t₁ t₂ k₁ k₂ x y =
      ∑' p : ℕ × ℕ,
        pochhammer b₁ p.1 * pochhammer b₂ p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
          pochhammer (-t₁) (p.1 * k₁) * pochhammer (-t₂) (p.2 * k₂) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 := by rfl

lemma discreteHumbert1Phi3_def (b₁ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteHumbert1Phi3 b₁ c t₁ t₂ k₁ k₂ x y =
      ∑' p : ℕ × ℕ,
        pochhammer b₁ p.1 *
          (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
          pochhammer (-t₁) (p.1 * k₁) * pochhammer (-t₂) (p.2 * k₂) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 := by rfl

lemma discreteHumbert2Phi1_def (a b₁ c t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteHumbert2Phi1 a b₁ c t k x y =
      ∑' p : ℕ × ℕ,
        pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-t) ((p.1 + p.2) * k) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 := by rfl

lemma discreteHumbert2Phi2_def (b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteHumbert2Phi2 b₁ b₂ c t k x y =
      ∑' p : ℕ × ℕ,
        pochhammer b₁ p.1 * pochhammer b₂ p.2 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-t) ((p.1 + p.2) * k) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 := by rfl

lemma discreteHumbert2Phi3_def (b₁ c t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteHumbert2Phi3 b₁ c t k x y =
      ∑' p : ℕ × ℕ,
        pochhammer b₁ p.1 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-t) ((p.1 + p.2) * k) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 := by rfl

/-! ### Finite-sum reduction lemmas in the terminating discrete regime -/

/-- When `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁ ≥ 1`, `k₂ ≥ 1`, every term of `\mathcal{F}_1^{(1)}`
outside `Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1)` vanishes for any `M₁ ≥ N₁`, `M₂ ≥ N₂`. -/
lemma discreteAppell1Term_eq_zero_of_not_mem_box (a b₁ b₂ c : ℂ)
    {N₁ N₂ M₁ M₂ k₁ k₂ : ℕ} (hM₁ : N₁ ≤ M₁) (hM₂ : N₂ ≤ M₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (x y : ℂ) {p : ℕ × ℕ}
    (hp : p ∉ Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1)) :
    discreteAppell1Term a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p = 0 := by
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  rcases hp with h1 | h2
  · have hlt : N₁ < p.1 * k₁ := by
      have : M₁ + 1 ≤ p.1 * k₁ := le_trans h1 (Nat.le_mul_of_pos_right p.1 hk₁)
      omega
    simp [discreteAppell1Term, pochhammer_neg_nat_eq_zero hlt]
  · have hlt : N₂ < p.2 * k₂ := by
      have : M₂ + 1 ≤ p.2 * k₂ := le_trans h2 (Nat.le_mul_of_pos_right p.2 hk₂)
      omega
    simp [discreteAppell1Term, pochhammer_neg_nat_eq_zero hlt]

/-- Finite-sum formula for `\mathcal{F}_1^{(1)}` when `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`,
`k₁, k₂ ≥ 1` on any box `[0, M₁] × [0, M₂]` containing `[0, N₁] × [0, N₂]`. -/
theorem discreteAppell1_eq_finset_sum (a b₁ b₂ c : ℂ)
    {N₁ N₂ M₁ M₂ k₁ k₂ : ℕ} (hM₁ : N₁ ≤ M₁) (hM₂ : N₂ ≤ M₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (x y : ℂ) :
    discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      ∑ p ∈ Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1),
        discreteAppell1Term a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
  rw [discreteAppell1]
  exact tsum_eq_sum fun p hp =>
    discreteAppell1Term_eq_zero_of_not_mem_box a b₁ b₂ c hM₁ hM₂ hk₁ hk₂ x y hp

/-- When `t = N : ℕ` and `k ≥ 1`, every term of `\mathcal{F}_1^{(2)}` outside
`Finset.range (M + 1) ×ˢ Finset.range (M + 1)` vanishes for any `M ≥ N`. -/
lemma discreteAppell2Term_eq_zero_of_not_mem_box (a b₁ b₂ c : ℂ)
    {N M k : ℕ} (hM : N ≤ M) (hk : 0 < k) (x y : ℂ) {p : ℕ × ℕ}
    (hp : p ∉ Finset.range (M + 1) ×ˢ Finset.range (M + 1)) :
    discreteAppell2Term a b₁ b₂ c (N : ℂ) k x y p = 0 := by
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  have hlt : N < (p.1 + p.2) * k := by
    have hsum : M + 1 ≤ p.1 + p.2 := by omega
    have : M + 1 ≤ (p.1 + p.2) * k := le_trans hsum (Nat.le_mul_of_pos_right _ hk)
    omega
  simp [discreteAppell2Term, pochhammer_neg_nat_eq_zero hlt]

/-- Finite-sum formula for `\mathcal{F}_1^{(2)}` when `t = N : ℕ`, `k ≥ 1` on any box
`[0, M] × [0, M]` with `M ≥ N`. -/
theorem discreteAppell2_eq_finset_sum (a b₁ b₂ c : ℂ)
    {N M k : ℕ} (hM : N ≤ M) (hk : 0 < k) (x y : ℂ) :
    discreteAppell2 a b₁ b₂ c (N : ℂ) k x y =
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        discreteAppell2Term a b₁ b₂ c (N : ℂ) k x y p := by
  rw [discreteAppell2]
  exact tsum_eq_sum fun p hp =>
    discreteAppell2Term_eq_zero_of_not_mem_box a b₁ b₂ c hM hk x y hp

/-- When `b₁ = -M₁ : ℕ` and `b₂ = -M₂ : ℕ`, `\mathcal{F}_1^{(1)}` reduces to a finite sum for all
complex `t₁, t₂, x, y` and all `k₁, k₂ : ℕ`. -/
theorem discreteAppell1_eq_finset_sum_of_neg_nat_b (a c t₁ t₂ : ℂ)
    (M₁ M₂ k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppell1 a (-(M₁ : ℂ)) (-(M₂ : ℂ)) c t₁ t₂ k₁ k₂ x y =
      ∑ p ∈ Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1),
        discreteAppell1Term a (-(M₁ : ℂ)) (-(M₂ : ℂ)) c t₁ t₂ k₁ k₂ x y p := by
  rw [discreteAppell1]
  refine tsum_eq_sum fun p hp => ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  rcases hp with h1 | h2
  · simp [discreteAppell1Term, pochhammer_neg_nat_eq_zero (by omega : M₁ < p.1)]
  · simp [discreteAppell1Term, pochhammer_neg_nat_eq_zero (by omega : M₂ < p.2)]

/-- When `a = -M : ℕ`, `\mathcal{F}_1^{(1)}` reduces to a finite sum for all complex
`b₁, b₂, t₁, t₂, x, y` and all `k₁, k₂ : ℕ`. -/
theorem discreteAppell1_eq_finset_sum_of_neg_nat_a (b₁ b₂ c t₁ t₂ : ℂ)
    (M k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppell1 (-(M : ℂ)) b₁ b₂ c t₁ t₂ k₁ k₂ x y =
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        discreteAppell1Term (-(M : ℂ)) b₁ b₂ c t₁ t₂ k₁ k₂ x y p := by
  rw [discreteAppell1]
  refine tsum_eq_sum fun p hp => ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  have hlt : M < p.1 + p.2 := by omega
  simp [discreteAppell1Term, pochhammer_neg_nat_eq_zero hlt]

/-- When `a = -M : ℕ`, `\mathcal{F}_1^{(2)}` reduces to a finite sum for all complex
`b₁, b₂, t, x, y` and all `k : ℕ`. -/
theorem discreteAppell2_eq_finset_sum_of_neg_nat_a (b₁ b₂ c t : ℂ)
    (M k : ℕ) (x y : ℂ) :
    discreteAppell2 (-(M : ℂ)) b₁ b₂ c t k x y =
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        discreteAppell2Term (-(M : ℂ)) b₁ b₂ c t k x y p := by
  rw [discreteAppell2]
  refine tsum_eq_sum fun p hp => ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  have hlt : M < p.1 + p.2 := by omega
  simp [discreteAppell2Term, pochhammer_neg_nat_eq_zero hlt]

end

end Papers.arxiv_2401_05677
