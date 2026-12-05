module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernstein Polynomial Certificates for Quotient Subordination

Computable integer Bernstein-basis verifier used by `QuotientSubordinationBoundary.lean` to
certify positivity of the degree-4 to degree-7 polynomials arising in the Miller--Mocanu
boundary-ray inequality for $1 < \alpha \le 2$.
-/

public section

namespace Papers.arxiv_2406_13328

section PolyBernstein

/-- Evaluates an integer coefficient list `cs` (constant term first) at `x : ℝ`. -/
def polyEvalZ (cs : List ℤ) (x : ℝ) : ℝ :=
  match cs with
  | [] => 0
  | c :: rest => (c : ℝ) + x * polyEvalZ rest x

/-- Scales an integer polynomial `cs` by `c : ℤ`. -/
def polyScaleZ (c : ℤ) (cs : List ℤ) : List ℤ :=
  cs.map (c * ·)

/-- Adds two integer coefficient lists termwise. -/
def polyAddZ : List ℤ → List ℤ → List ℤ
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: polyAddZ ps qs

/-- Multiplies two integer polynomials given in monomial coefficient form. -/
def polyMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | p :: ps, qs => polyAddZ (polyScaleZ p qs) (0 :: polyMulZ ps qs)

/-- Raises an integer polynomial `p` to a natural power. -/
def polyPowZ (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => polyMulZ p (polyPowZ p k)

/-- Strips trailing zeros from an integer coefficient list. -/
def polyNormZ : List ℤ → List ℤ
  | [] => []
  | c :: rest =>
    match polyNormZ rest with
    | [] => if c == 0 then [] else [c]
    | r => c :: r

/-- Reparameterizes `cs` from `[a, b]` to `[0, 1]` via `x ↦ a + (b - a) * t`. -/
def shiftPolyZ (cs : List ℤ) (a b : ℤ) : List ℤ :=
  match cs with
  | [] => []
  | c :: rest => polyAddZ [c] (polyMulZ [a, b - a] (shiftPolyZ rest a b))

private lemma polyEvalZ_cons (c : ℤ) (rest : List ℤ) (x : ℝ) :
    polyEvalZ (c :: rest) x = (c : ℝ) + x * polyEvalZ rest x := rfl

private lemma polyEvalZ_scale (c : ℤ) (cs : List ℤ) (x : ℝ) :
    polyEvalZ (polyScaleZ c cs) x = (c : ℝ) * polyEvalZ cs x := by
  induction cs with
  | nil => simp [polyScaleZ, polyEvalZ]
  | cons p ps ih =>
    simp only [polyScaleZ, List.map_cons, polyEvalZ_cons, Int.cast_mul]
    change (c : ℝ) * (p : ℝ) + x * polyEvalZ (polyScaleZ c ps) x = _
    rw [ih]
    ring

private lemma polyEvalZ_add (ps qs : List ℤ) (x : ℝ) :
    polyEvalZ (polyAddZ ps qs) x = polyEvalZ ps x + polyEvalZ qs x := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp [polyAddZ, polyEvalZ]
  | cons p ps ih =>
    cases qs with
    | nil => simp [polyAddZ, polyEvalZ]
    | cons q qs =>
      simp only [polyAddZ, polyEvalZ_cons, Int.cast_add, ih qs]
      ring

private lemma polyEvalZ_mul (ps qs : List ℤ) (x : ℝ) :
    polyEvalZ (polyMulZ ps qs) x = polyEvalZ ps x * polyEvalZ qs x := by
  induction ps with
  | nil => simp [polyMulZ, polyEvalZ]
  | cons p ps ih =>
    simp only [polyMulZ, polyEvalZ_add, polyEvalZ_scale, polyEvalZ_cons, Int.cast_zero, zero_add,
      ih]
    ring

private lemma polyEvalZ_pow (p : List ℤ) (k : ℕ) (x : ℝ) :
    polyEvalZ (polyPowZ p k) x = (polyEvalZ p x) ^ k := by
  induction k with
  | zero => simp [polyPowZ, polyEvalZ]
  | succ k ih =>
    simp only [polyPowZ, polyEvalZ_mul, ih, pow_succ']

private lemma polyEvalZ_norm (cs : List ℤ) (x : ℝ) :
    polyEvalZ (polyNormZ cs) x = polyEvalZ cs x := by
  induction cs with
  | nil => simp [polyNormZ, polyEvalZ]
  | cons c rest ih =>
    simp only [polyNormZ, polyEvalZ_cons]
    cases h : polyNormZ rest with
    | nil =>
      have hrest : polyEvalZ rest x = 0 := by rw [← ih, h]; rfl
      by_cases hc : c == 0
      · have hc0 : c = 0 := beq_iff_eq.mp hc
        simp [hc0, polyEvalZ, hrest]
      · simp [hc, polyEvalZ_cons, polyEvalZ, hrest]
    | cons r rs =>
      simp only [polyEvalZ_cons, ← ih, h]

private lemma polyEvalZ_shiftPoly (cs : List ℤ) (a b : ℤ) (t : ℝ) :
    polyEvalZ (shiftPolyZ cs a b) t = polyEvalZ cs ((a : ℝ) + ((b : ℝ) - a) * t) := by
  induction cs with
  | nil => simp [shiftPolyZ, polyEvalZ]
  | cons c rest ih =>
    simp only [shiftPolyZ, polyEvalZ_add, polyEvalZ_mul, polyEvalZ, ih]
    push_cast
    ring

/-- Scaled integer Bernstein-basis coefficients of a polynomial given in monomial form `ds`. -/
def bernCoeffsZ (ds : List ℤ) : List ℤ :=
  let n := ds.length - 1
  (List.range ds.length).map fun m ↦
    ((List.range (min m n + 1)).map fun j ↦
      ds.getD j 0 *
        ((Nat.choose m j * Nat.factorial j * Nat.factorial (n - j) : ℕ) : ℤ)).sum

/-- Monomial coefficient list for the `m`-th weighted Bernstein basis term of `bs`. -/
def bernTermPolyZ (bs : List ℤ) (m : ℕ) : List ℤ :=
  let n := bs.length - 1
  polyMulZ [bs.getD m 0 * (Nat.choose n m : ℤ)]
    (polyMulZ (polyPowZ [0, 1] m) (polyPowZ [1, -1] (n - m)))

/-- Reconstructs the monomial coefficient list from scaled Bernstein coefficients `bs`. -/
def bernToMonoZ (bs : List ℤ) : List ℤ :=
  (List.range bs.length).foldl (fun acc m ↦ polyAddZ acc (bernTermPolyZ bs m)) []

private lemma polyEvalZ_bernTermPoly (bs : List ℤ) (m : ℕ) (t : ℝ) :
    polyEvalZ (bernTermPolyZ bs m) t =
      ((bs.getD m 0 : ℝ) * (Nat.choose (bs.length - 1) m : ℝ)) *
        t ^ m * (1 - t) ^ (bs.length - 1 - m) := by
  simp only [bernTermPolyZ, polyEvalZ_mul, polyEvalZ_pow, polyEvalZ]
  push_cast
  ring

private lemma polyEvalZ_foldl_bernTermPoly (bs : List ℤ) (k : ℕ) (acc : List ℤ) (t : ℝ) :
    polyEvalZ ((List.range k).foldl (fun a m ↦ polyAddZ a (bernTermPolyZ bs m)) acc) t =
      polyEvalZ acc t + ∑ m ∈ Finset.range k, polyEvalZ (bernTermPolyZ bs m) t := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, polyEvalZ_add, ih]
    ring

private lemma polyEvalZ_bernToMono (bs : List ℤ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hbs : bs.all (0 ≤ ·) = true) :
    0 ≤ polyEvalZ (bernToMonoZ bs) t := by
  simp only [bernToMonoZ, polyEvalZ_foldl_bernTermPoly, polyEvalZ, zero_add]
  refine Finset.sum_nonneg fun m hm ↦ ?_
  rw [polyEvalZ_bernTermPoly]
  have hm_lt : m < bs.length := Finset.mem_range.mp hm
  have hbm : (0 : ℤ) ≤ bs.getD m 0 := by
    rw [List.all_eq_true] at hbs
    have hmem : bs[m] ∈ bs := List.getElem_mem hm_lt
    have h0 := decide_eq_true_eq.mp (hbs bs[m] hmem)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt] using h0
  have hbm_r : (0 : ℝ) ≤ (bs.getD m 0 : ℝ) := by exact_mod_cast hbm
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  positivity

/-- Verifies nonnegativity of `cs` on `[a, b]` by checking nonnegativity of its scaled
Bernstein coefficients and exact monomial reconstruction. -/
def bernSubintervalCheckZ (cs : List ℤ) (a b : ℤ) : Bool :=
  let ds := shiftPolyZ cs a b
  let bs := bernCoeffsZ ds
  let fac : ℤ := (Nat.factorial (ds.length - 1) : ℤ)
  bs.all (0 ≤ ·) && (polyNormZ (bernToMonoZ bs) == polyNormZ (polyScaleZ fac ds))

private lemma polyEvalZ_nonneg_of_bernSubintervalCheck (cs : List ℤ) (a b : ℤ)
    (hab : a < b) (hchk : bernSubintervalCheckZ cs a b = true)
    {x : ℝ} (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    0 ≤ polyEvalZ cs x := by
  dsimp only [bernSubintervalCheckZ] at hchk
  rw [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hall, hnorm⟩
  set ds := shiftPolyZ cs a b
  set bs := bernCoeffsZ ds
  set fac : ℤ := (Nat.factorial (ds.length - 1) : ℤ)
  have hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Int.cast_lt.mpr hab)
  let t : ℝ := (x - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) hba_pos.le
  have ht1 : t ≤ 1 := (div_le_one hba_pos).mpr (sub_le_sub_right hxb (a : ℝ))
  have hx_eq : (a : ℝ) + ((b : ℝ) - (a : ℝ)) * t = x := by
    dsimp [t]
    rw [mul_div_cancel₀ _ hba_pos.ne']
    ring
  have hpos := polyEvalZ_bernToMono bs t ht0 ht1 hall
  have hfac_pos : (0 : ℝ) < (fac : ℝ) := by
    dsimp [fac]
    exact_mod_cast Nat.factorial_pos (ds.length - 1)
  have heq : polyEvalZ (bernToMonoZ bs) t = (fac : ℝ) * polyEvalZ cs x := by
    calc
      polyEvalZ (bernToMonoZ bs) t = polyEvalZ (polyNormZ (bernToMonoZ bs)) t :=
        (polyEvalZ_norm _ t).symm
      _ = polyEvalZ (polyNormZ (polyScaleZ fac ds)) t := by rw [hnorm]
      _ = polyEvalZ (polyScaleZ fac ds) t := polyEvalZ_norm _ t
      _ = (fac : ℝ) * polyEvalZ ds t := polyEvalZ_scale fac ds t
      _ = (fac : ℝ) * polyEvalZ cs ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * t) := by
        rw [polyEvalZ_shiftPoly cs a b t]
      _ = (fac : ℝ) * polyEvalZ cs x := by rw [hx_eq]
  rw [heq] at hpos
  exact nonneg_of_mul_nonneg_right hpos hfac_pos

/-- Checks nonnegativity of `cs` across all adjacent intervals in a sorted list of integer cuts. -/
def bernGridCheckZ (cs : List ℤ) : List ℤ → Bool
  | [] => false
  | [_] => false
  | [a, b] => decide (a < b) && bernSubintervalCheckZ cs a b
  | a :: b :: c :: rest =>
    decide (a < b) && bernSubintervalCheckZ cs a b && bernGridCheckZ cs (b :: c :: rest)

private lemma polyEvalZ_nonneg_of_bernGridCheck (cs : List ℤ) :
    ∀ cuts : List ℤ, bernGridCheckZ cs cuts = true →
      ∀ x : ℝ, (cuts.headD 0 : ℝ) ≤ x → x ≤ (cuts.getLastD 0 : ℝ) → 0 ≤ polyEvalZ cs x
  | [], h, _, _, _ => by simp [bernGridCheckZ] at h
  | [_], h, _, _, _ => by simp [bernGridCheckZ] at h
  | [a, b], h, x, hax, hxb => by
    simp only [bernGridCheckZ, Bool.and_eq_true, decide_eq_true_eq] at h
    exact polyEvalZ_nonneg_of_bernSubintervalCheck cs a b h.1 h.2 hax hxb
  | a :: b :: c :: rest, h, x, hax, hxb => by
    simp only [bernGridCheckZ, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_or_gt x (b : ℝ) with hxb' | hbx
    · exact polyEvalZ_nonneg_of_bernSubintervalCheck cs a b h.1.1 h.1.2 hax hxb'
    · exact polyEvalZ_nonneg_of_bernGridCheck cs (b :: c :: rest) h.2 x hbx.le hxb

/-- Integer coefficient polynomial `RL₀` (degree 4 in `100 * k`) certifying the lower
ray-splitting bound. -/
def polyRL0Z (c100 p100 Brl100 : ℤ) : List ℤ :=
  [ 16000 * Brl100 * c100 ^ 2 * p100 + 400000 * Brl100 * c100 * p100 +
      40000000 * Brl100 * c100 + 1000000000 * Brl100
  , -(4000 * Brl100 * c100 * p100) + 400000 * Brl100 * c100
  , -(16000 * c100 ^ 2)
  , 8000 * c100
  , -1000 ]

/-- Integer coefficient polynomial `P₀` (degree 7 in `100 * k`) for the constant-in-`s`
boundary-ray coefficient. -/
def polyP0Z (c100 p100 Bar100 : ℤ) : List ℤ :=
  [ 1280000000000 * Bar100 * c100 ^ 2 * p100 + 32000000000000 * Bar100 * c100 * p100 +
      3200000000000000 * Bar100 * c100 + 80000000000000000 * Bar100
  , 38400000000 * Bar100 * c100 ^ 2 * p100 + 640000000000 * Bar100 * c100 * p100 +
      128000000000000 * Bar100 * c100 + 2400000000000000 * Bar100 -
      5760000000000 * c100 ^ 3 - 144000000000000 * c100 ^ 2
  , 384000000 * Bar100 * c100 ^ 2 * p100 + 1920000000000 * Bar100 * c100 +
      24000000000000 * Bar100 - 172800000000 * c100 ^ 3 + 72000000000000 * c100
  , 1280000 * Bar100 * c100 ^ 2 * p100 - 64000000 * Bar100 * c100 * p100 +
      12800000000 * Bar100 * c100 + 80000000000 * Bar100 - 1728000000 * c100 ^ 3 +
      86400000000 * c100 ^ 2 + 1080000000000 * c100 - 9000000000000
  , -(320000 * Bar100 * c100 * p100) + 32000000 * Bar100 * c100 - 5760000 * c100 ^ 3 +
      1152000000 * c100 ^ 2 - 10800000000 * c100 - 180000000000
  , 4320000 * c100 ^ 2 - 252000000 * c100
  , 18000000 - 1080000 * c100
  , 90000 ]

/-- Integer coefficient polynomial `P₁` (degree 7 in `100 * k`) for the linear-in-`s`
boundary-ray coefficient. -/
def polyP1Z (c100 p100 Bar100 : ℤ) : List ℤ :=
  [ 12800000000 * Bar100 * c100 ^ 2 * p100 + 640000000000 * Bar100 * c100 * p100 +
      64000000000000 * Bar100 * c100 + 2400000000000000 * Bar100
  , 256000000 * Bar100 * c100 ^ 2 * p100 + 9600000000 * Bar100 * c100 * p100 +
      2240000000000 * Bar100 * c100 + 64000000000000 * Bar100 -
      25600000000 * c100 ^ 3 - 2080000000000 * c100 ^ 2
  , 1280000 * Bar100 * c100 ^ 2 * p100 + 25600000000 * Bar100 * c100 +
      560000000000 * Bar100 - 768000000 * c100 ^ 3 - 28800000000 * c100 ^ 2 +
      1040000000000 * c100
  , -(320000 * Bar100 * c100 * p100) + 96000000 * Bar100 * c100 + 1600000000 * Bar100 -
      7680000 * c100 ^ 3 + 240000000 * c100 ^ 2 + 19200000000 * c100 - 130000000000
  , -(25600 * c100 ^ 3) + 5120000 * c100 ^ 2 + 24000000 * c100 - 2600000000
  , 19200 * c100 ^ 2 - 1120000 * c100 - 9000000
  , 80000 - 4800 * c100
  , 400 ]

/-- Integer coefficient polynomial `P₂` (degree 5 in `100 * k`) for the `s²` and `s³`
boundary-ray coefficients. -/
def polyP2Z (c100 p100 Bar100 : ℤ) : List ℤ :=
  [ 80000000 * Bar100 * c100 * p100 + 8000000000 * Bar100 * c100 + 600000000000 * Bar100
  , 800000 * Bar100 * c100 * p100 + 240000000 * Bar100 * c100 + 14000000000 * Bar100 -
      160000000 * c100 ^ 2
  , 1600000 * Bar100 * c100 + 100000000 * Bar100 - 3200000 * c100 ^ 2 + 80000000 * c100
  , 200000 * Bar100 - 16000 * c100 ^ 2 + 1600000 * c100 - 10000000
  , 8000 * c100 - 200000
  , -1000 ]

/-- Joint Bernstein-grid certificate checker for `polyRL0Z`, `polyP0Z`, `polyP1Z`, and
`polyP2Z` across the subdivision `[0, 50, 100, 150, 2*c100, 3*c100, 4*c100]`. -/
def intervalPolysCheckZ (p100 c100 Brl100 Bar100 : ℤ) : Bool :=
  let cuts : List ℤ := [0, 50, 100, 150, 2 * c100, 3 * c100, 4 * c100]
  bernGridCheckZ (polyRL0Z c100 p100 Brl100) cuts &&
  bernGridCheckZ (polyP0Z c100 p100 Bar100) cuts &&
  bernGridCheckZ (polyP1Z c100 p100 Bar100) cuts &&
  bernGridCheckZ (polyP2Z c100 p100 Bar100) cuts

lemma intervalPolysCheckZ_sound {p100 c100 Brl100 Bar100 : ℤ}
    (hchk : intervalPolysCheckZ p100 c100 Brl100 Bar100 = true) {k : ℝ}
    (hk0 : 0 ≤ k) (hkc : k ≤ 4 * ((c100 : ℝ) / 100)) :
    0 ≤ polyEvalZ (polyRL0Z c100 p100 Brl100) (100 * k) ∧
      0 ≤ polyEvalZ (polyP0Z c100 p100 Bar100) (100 * k) ∧
      0 ≤ polyEvalZ (polyP1Z c100 p100 Bar100) (100 * k) ∧
      0 ≤ polyEvalZ (polyP2Z c100 p100 Bar100) (100 * k) := by
  dsimp only [intervalPolysCheckZ] at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have hhead : (([0, 50, 100, 150, 2 * c100, 3 * c100, 4 * c100] : List ℤ).headD 0 : ℝ) = 0 := by
    simp
  have hlast : (([0, 50, 100, 150, 2 * c100, 3 * c100, 4 * c100] : List ℤ).getLastD 0 : ℝ) =
      4 * (c100 : ℝ) := by
    simp
  have hm0 : 0 ≤ 100 * k := by linarith
  have hmc : 100 * k ≤ 4 * (c100 : ℝ) := by linarith
  refine ⟨polyEvalZ_nonneg_of_bernGridCheck _ _ h1 (100 * k) (hhead ▸ hm0) (hlast ▸ hmc),
    polyEvalZ_nonneg_of_bernGridCheck _ _ h2 (100 * k) (hhead ▸ hm0) (hlast ▸ hmc),
    polyEvalZ_nonneg_of_bernGridCheck _ _ h3 (100 * k) (hhead ▸ hm0) (hlast ▸ hmc),
    polyEvalZ_nonneg_of_bernGridCheck _ _ h4 (100 * k) (hhead ▸ hm0) (hlast ▸ hmc)⟩

lemma intervalPolysCheckZ_1 : intervalPolysCheckZ 50 84 57 165 = true := by decide
lemma intervalPolysCheckZ_2 : intervalPolysCheckZ 54 86 59 168 = true := by decide
lemma intervalPolysCheckZ_3 : intervalPolysCheckZ 58 90 64 178 = true := by decide
lemma intervalPolysCheckZ_4 : intervalPolysCheckZ 62 92 66 180 = true := by decide
lemma intervalPolysCheckZ_5 : intervalPolysCheckZ 68 96 70 188 = true := by decide
lemma intervalPolysCheckZ_6 : intervalPolysCheckZ 75 100 75 196 = true := by decide

lemma polyEvalZ_polyRL0Z_scaled {c100 p100 Brl100 : ℤ} {c p_lo Brl k : ℝ}
    (hp_lo : p_lo = (p100 : ℝ) / 100) (hc_eq : c = (c100 : ℝ) / 100)
    (hBrl_eq : Brl = (Brl100 : ℝ) / 100) :
    polyEvalZ (polyRL0Z c100 p100 Brl100) (100 * k) =
      10 ^ 11 * (Brl * (16 * c ^ 2 * p_lo - 4 * c * k * p_lo + 4 * c * k +
        4 * c * p_lo + 4 * c + 1) - k ^ 2 * (4 * c - k) ^ 2) := by
  simp only [polyRL0Z, polyEvalZ, hp_lo, hc_eq, hBrl_eq]
  push_cast
  ring

lemma polyEvalZ_polyP0Z_scaled {c100 p100 Bar100 : ℤ} {c p_lo Bar k : ℝ}
    (hp_lo : p_lo = (p100 : ℝ) / 100) (hc_eq : c = (c100 : ℝ) / 100)
    (hBar_eq : Bar = (Bar100 : ℝ) / 100) :
    polyEvalZ (polyP0Z c100 p100 Bar100) (100 * k) =
      10 ^ 18 * ((k + 1) ^ 3 * (8 * Bar * (16 * c ^ 2 * p_lo - 4 * c * k * p_lo +
        4 * c * k + 4 * c * p_lo + 4 * c + 1) -
        9 * k * (4 * c - k) ^ 2 * (4 * c - k + 1))) := by
  simp only [polyP0Z, polyEvalZ, hp_lo, hc_eq, hBar_eq]
  push_cast
  ring

lemma polyEvalZ_polyP1Z_scaled {c100 p100 Bar100 : ℤ} {c p_lo Bar k : ℝ}
    (hp_lo : p_lo = (p100 : ℝ) / 100) (hc_eq : c = (c100 : ℝ) / 100)
    (hBar_eq : Bar = (Bar100 : ℝ) / 100) :
    polyEvalZ (polyP1Z c100 p100 Bar100) (100 * k) =
      10 ^ 16 * ((k + 1) ^ 2 * (8 * Bar * ((16 * c ^ 2 * p_lo - 4 * c * k * p_lo +
        4 * c * k + 4 * c * p_lo + 4 * c + 1) +
        2 * (4 * c * k + 2 * c * p_lo + 2 * c + k + 1)) -
        k * (4 * c - k) ^ 2 * (16 * c * k + 16 * c - 4 * k ^ 2 + 13))) := by
  simp only [polyP1Z, polyEvalZ, hp_lo, hc_eq, hBar_eq]
  push_cast
  ring

lemma polyEvalZ_polyP2Z_scaled {c100 p100 Bar100 : ℤ} {c p_lo Bar k : ℝ}
    (hp_lo : p_lo = (p100 : ℝ) / 100) (hc_eq : c = (c100 : ℝ) / 100)
    (hBar_eq : Bar = (Bar100 : ℝ) / 100) :
    polyEvalZ (polyP2Z c100 p100 Bar100) (100 * k) =
      10 ^ 13 * ((k + 1) * (2 * Bar * (2 * (4 * c * k + 2 * c * p_lo + 2 * c + k + 1) +
        (k + 1) ^ 2) - k * (4 * c - k) ^ 2 * (k + 1))) := by
  simp only [polyP2Z, polyEvalZ, hp_lo, hc_eq, hBar_eq]
  push_cast
  ring

end PolyBernstein

end Papers.arxiv_2406_13328
