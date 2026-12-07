module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v2),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2411_03451.SawinEntropy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational-Bernstein Polynomial Certificates for Sawin Submodularity

Polynomial arithmetic and four rational-Bernstein certificates for `numDW ≥ 0` supporting
Lemma S1 (`sawinRatio_submod`) in §4.2 of `arXiv:2411.03451v2` (*Redundancy Is
All You Need (for CSP Sparsification)* by Joshua Brakensiek and Venkatesan Guruswami), proved under
standard Lean axioms via William Sawin's submodularity transformation
`L(z) = log(binEntropy(e^{-z}))` and rational-Bernstein certificates for `W'(u) ≥ 0`.

## Main results

- `numDW`, `deriv_alg_id`, `r1Poly_nonneg`, `r2Poly_nonneg`, `r3Poly_nonneg`, `r4Poly_nonneg`.
-/

public section

namespace Papers.arxiv_2411_03451


/-! ### Section 1: Polynomial Arithmetic and Generic 2-Variable Certificate Evaluators -/

section PolyCertHelpers

/-- Helper `addZ` for rational-Bernstein certificate verification. -/
@[expose] def addZ : PolyZ → PolyZ → PolyZ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: addZ as bs

theorem evalZ_addZ : ∀ (p q : PolyZ) (x : ℝ), evalZ (addZ p q) x = evalZ p x + evalZ q x
  | [], q, x => by simp [addZ]
  | a :: as, [], x => by simp [addZ]
  | a :: as, b :: bs, x => by simp only [addZ, evalZ_cons, evalZ_addZ, Int.cast_add]; ring

/-- Helper `scaleZ` for rational-Bernstein certificate verification. -/
@[expose] def scaleZ (c : ℤ) : PolyZ → PolyZ
  | [] => []
  | a :: as => (c * a) :: scaleZ c as

private lemma length_scaleZ (c : ℤ) : ∀ p : PolyZ, (scaleZ c p).length = p.length
  | [] => rfl
  | _ :: as => congrArg Nat.succ (length_scaleZ c as)

theorem evalZ_scaleZ (c : ℤ) : ∀ (p : PolyZ) (x : ℝ),
    evalZ (scaleZ c p) x = (c : ℝ) * evalZ p x
  | [], x => by simp [scaleZ]
  | a :: as, x => by simp only [scaleZ, evalZ_cons, evalZ_scaleZ, Int.cast_mul]; ring

/-- Helper `mulZ` for rational-Bernstein certificate verification. -/
@[expose] def mulZ : PolyZ → PolyZ → PolyZ
  | [], _ => []
  | a :: as, q => addZ (scaleZ a q) (0 :: mulZ as q)

theorem evalZ_mulZ : ∀ (p q : PolyZ) (x : ℝ), evalZ (mulZ p q) x = evalZ p x * evalZ q x
  | [], q, x => by simp [mulZ]
  | a :: as, q, x => by
    simp only [mulZ, evalZ_addZ, evalZ_scaleZ, evalZ_cons, evalZ_mulZ, Int.cast_zero, zero_add]
    ring

/-- Helper `powZ` for rational-Bernstein certificate verification. -/
@[expose] def powZ : PolyZ → ℕ → PolyZ
  | _, 0 => [1]
  | p, n + 1 => mulZ p (powZ p n)

theorem evalZ_powZ (p : PolyZ) : ∀ (n : ℕ) (x : ℝ), evalZ (powZ p n) x = (evalZ p x) ^ n
  | 0, x => by simp [powZ]
  | n + 1, x => by simp [powZ, evalZ_mulZ, evalZ_powZ, pow_succ']

/-- Trim trailing zeros from a polynomial coefficient list. -/
@[expose] def trimZ : PolyZ → PolyZ
  | [] => []
  | c :: cs => match trimZ cs with
    | [] => if c = 0 then [] else [c]
    | t => c :: t

theorem evalZ_trimZ : ∀ (p : PolyZ) (x : ℝ), evalZ (trimZ p) x = evalZ p x
  | [], _ => rfl
  | c :: cs, x => by
    dsimp only [trimZ]
    have ih := evalZ_trimZ cs x
    cases ht : trimZ cs with
    | nil =>
      rw [ht] at ih
      by_cases hc : c = 0
      · subst hc; simp [← ih]
      · simp [hc, ← ih]
    | cons d ds =>
      rw [ht] at ih
      simp only [evalZ_cons] at ih ⊢
      rw [ih]

theorem evalZ_eq_pow_mul_drop : ∀ (k : ℕ) (p : PolyZ) (x : ℝ),
    p.take k = List.replicate k 0 → evalZ p x = x ^ k * evalZ (p.drop k) x
  | 0, p, x, _ => by simp
  | k + 1, [], x, h => by simp at h
  | k + 1, c :: cs, x, h => by
    simp only [List.take_succ_cons, List.replicate_succ, List.cons.injEq] at h
    have ih := evalZ_eq_pow_mul_drop k cs x h.2
    simp only [h.1, evalZ_cons, Int.cast_zero, zero_add, List.drop_succ_cons]
    rw [ih, pow_succ']; ring

private lemma bernsteinSumZ_nil' (u v : ℝ) : bernsteinSumZ [] u v = 0 := rfl

private lemma bernsteinSumZ_cons' (b : ℤ) (bs : List ℤ) (u v : ℝ) :
    bernsteinSumZ (b :: bs) u v = (b : ℝ) * v ^ bs.length + u * bernsteinSumZ bs u v := rfl

private lemma bernsteinSumZ_scaleZ (c : ℤ) : ∀ (bs : List ℤ) (u v : ℝ),
    bernsteinSumZ (scaleZ c bs) u v = (c : ℝ) * bernsteinSumZ bs u v
  | [], _, _ => by simp [scaleZ, bernsteinSumZ_nil']
  | b :: bs, u, v => by
    simp only [scaleZ, bernsteinSumZ_cons', length_scaleZ, bernsteinSumZ_scaleZ, Int.cast_mul]; ring

private lemma bernsteinSumZ_zipWith_add : ∀ {l₁ l₂ : List ℤ} (_ : l₁.length = l₂.length) (u v : ℝ),
    bernsteinSumZ (List.zipWith (· + ·) l₁ l₂) u v = bernsteinSumZ l₁ u v + bernsteinSumZ l₂ u v
  | [], [], _, _, _ => by simp [bernsteinSumZ_nil']
  | a :: as, b :: bs, h, u, v => by
    have hlen : as.length = bs.length := by simpa using h
    have ih := bernsteinSumZ_zipWith_add hlen u v
    simp only [List.zipWith_cons_cons, bernsteinSumZ_cons', List.length_zipWith, hlen, min_self,
      Int.cast_add, ih]
    ring

private lemma bernsteinSumZ_append_zero : ∀ (bs : List ℤ) (u v : ℝ),
    bernsteinSumZ (bs ++ [0]) u v = v * bernsteinSumZ bs u v
  | [], _, _ => by simp [bernsteinSumZ_cons', bernsteinSumZ_nil']
  | b :: bs, u, v => by
    simp only [List.cons_append, bernsteinSumZ_cons', List.length_append, List.length_singleton,
      bernsteinSumZ_append_zero, pow_succ']
    ring

/-- One Pascal-triangle degree-elevation step on a Bernstein coefficient list. -/
@[expose] def pascalStepZ (row : List ℤ) : List ℤ :=
  List.zipWith (· + ·) (0 :: row) (row ++ [0])

private lemma length_pascalStepZ (row : List ℤ) : (pascalStepZ row).length = row.length + 1 := by
  simp [pascalStepZ]

private lemma bernsteinSumZ_pascalStepZ (row : List ℤ) (u v : ℝ) :
    bernsteinSumZ (pascalStepZ row) u v = (u + v) * bernsteinSumZ row u v := by
  rw [pascalStepZ, bernsteinSumZ_zipWith_add (by simp), bernsteinSumZ_cons',
    bernsteinSumZ_append_zero]
  simp only [Int.cast_zero, zero_mul, zero_add]; ring

/-- Auxiliary Bernstein-basis conversion helper for `[0, r / q]`. -/
@[expose] def bernCoeffsAuxZ : PolyZ → ℤ → ℤ → List ℤ × List ℤ × ℤ
  | [], _, _ => ([], [1], 1)
  | [c], _, _ => ([c], [1], 1)
  | c :: c2 :: cs2, r, q =>
    let (bs, pasc, qpow) := bernCoeffsAuxZ (c2 :: cs2) r q
    let pasc2 := pascalStepZ pasc
    let qpow2 := q * qpow
    let t1 := scaleZ (c * qpow2) pasc2
    let t2 := 0 :: scaleZ r bs
    (List.zipWith (· + ·) t1 t2, pasc2, qpow2)

private lemma bernCoeffsAuxZ_spec (r q : ℤ) (x : ℝ) : ∀ p : PolyZ,
    let (bs, pasc, qpow) := bernCoeffsAuxZ p r q
    bs.length = p.length ∧ pasc.length = max 1 p.length ∧ qpow = q ^ (p.length - 1) ∧
      bernsteinSumZ pasc ((q : ℝ) * x) ((r : ℝ) - (q : ℝ) * x) = (r : ℝ) ^ (p.length - 1) ∧
      bernsteinSumZ bs ((q : ℝ) * x) ((r : ℝ) - (q : ℝ) * x) =
        ((q * r) ^ (p.length - 1) : ℤ) * evalZ p x
  | [] => by simp [bernCoeffsAuxZ, bernsteinSumZ_nil', bernsteinSumZ_cons']
  | [c] => by simp [bernCoeffsAuxZ, bernsteinSumZ_nil', bernsteinSumZ_cons']
  | c :: c2 :: cs2 => by
    obtain ⟨hbs, hpasc, hqp, hsumP, hsumB⟩ := bernCoeffsAuxZ_spec r q x (c2 :: cs2)
    dsimp only [bernCoeffsAuxZ]
    set res := bernCoeffsAuxZ (c2 :: cs2) r q
    have hp1 : res.2.1.length = (c2 :: cs2).length := by rw [hpasc]; simp
    have hlen12 : (scaleZ (c * (q * res.2.2)) (pascalStepZ res.2.1)).length =
        (0 :: scaleZ r res.1).length := by
      simp [length_scaleZ, length_pascalStepZ, hp1, hbs]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen12, length_scaleZ, hbs]
    · simp [length_pascalStepZ, hp1]
    · rw [hqp]; simp [pow_succ']
    · rw [bernsteinSumZ_pascalStepZ, hsumP]
      simp [show (q : ℝ) * x + ((r : ℝ) - (q : ℝ) * x) = r by ring, pow_succ']
    · rw [bernsteinSumZ_zipWith_add hlen12, bernsteinSumZ_scaleZ, bernsteinSumZ_pascalStepZ,
        hsumP, bernsteinSumZ_cons', bernsteinSumZ_scaleZ, hsumB, hqp]
      simp only [evalZ_cons, Int.cast_zero, zero_mul, zero_add, List.length_cons,
        Nat.add_sub_cancel, Int.cast_mul, Int.cast_pow,
        show (q : ℝ) * x + ((r : ℝ) - (q : ℝ) * x) = r by ring, pow_succ']
      ring

/-- Helper `checkBernZ` for rational-Bernstein certificate verification. -/
@[expose] def checkBernZ (p : PolyZ) (r q : ℤ) : Bool :=
  (bernCoeffsAuxZ p r q).1.all (0 ≤ ·)

theorem nonneg_of_checkBernZ {p : PolyZ} {r q : ℤ} (hr : 0 < r) (hq : 0 < q)
    (hchk : checkBernZ p r q = true) {x : ℝ} (hx0 : 0 ≤ x) (hxr : (q : ℝ) * x ≤ (r : ℝ)) :
    0 ≤ evalZ p x := by
  dsimp only [checkBernZ] at hchk
  simp only [List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨_, _, _, _, hsumB⟩ := bernCoeffsAuxZ_spec r q x p
  have hqr_pos : (0 : ℝ) < ((q * r) ^ (p.length - 1) : ℤ) := by
    have hr0 : (0 : ℝ) < r := Int.cast_pos.mpr hr
    have hq0 : (0 : ℝ) < q := Int.cast_pos.mpr hq
    push_cast; positivity
  have hsum_nn : 0 ≤ bernsteinSumZ (bernCoeffsAuxZ p r q).1 ((q : ℝ) * x) ((r : ℝ) - (q : ℝ) * x) :=
    bernsteinSumZ_nonneg _ hchk (mul_nonneg (by exact_mod_cast hq.le) hx0) (sub_nonneg.mpr hxr)
  rw [hsumB] at hsum_nn
  exact nonneg_of_mul_nonneg_right hsum_nn hqr_pos

theorem evalZ_nonneg_of_all_nonneg : ∀ (p : PolyZ) {x : ℝ},
    p.all (0 ≤ ·) = true → 0 ≤ x → 0 ≤ evalZ p x
  | [], _, _, _ => le_rfl
  | c :: cs, x, h, hx => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast h.1
    have ih := evalZ_nonneg_of_all_nonneg cs h.2 hx
    rw [evalZ_cons]; positivity

theorem evalZ_nonpos_of_all_nonpos : ∀ (p : PolyZ) {x : ℝ},
    p.all (· ≤ 0) = true → 0 ≤ x → evalZ p x ≤ 0
  | [], _, _, _ => le_rfl
  | c :: cs, x, h, hx => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : (c : ℝ) ≤ 0 := by exact_mod_cast h.1
    have ih := evalZ_nonpos_of_all_nonpos cs h.2 hx
    rw [evalZ_cons]; nlinarith

/-- Helper `evalUatV4` for rational-Bernstein certificate verification. -/
@[expose] def evalUatV4 : PolyZ → PolyZ
  | [] => []
  | c :: cs => addZ [c] (mulZ [0, 0, 0, 0, 1] (evalUatV4 cs))

theorem evalZ_evalUatV4 : ∀ (cs : PolyZ) (v : ℝ),
    evalZ (evalUatV4 cs) v = evalZ cs (v ^ 4)
  | [], _ => rfl
  | c :: cs, v => by
    rw [evalUatV4, evalZ_addZ, evalZ_mulZ, evalZ_evalUatV4 cs v]
    simp only [evalZ_cons, evalZ_nil, Int.cast_zero, zero_add, mul_zero, add_zero]
    ring

/-- Helper `substQuadZ` for rational-Bernstein certificate verification. -/
@[expose] def substQuadZ : PolyZ → PolyZ
  | [] => []
  | [c] => [c]
  | c :: c2 :: cs2 =>
    addZ (scaleZ (4 ^ (c2 :: cs2).length) [c]) (mulZ [1, 2, 1] (substQuadZ (c2 :: cs2)))

theorem evalZ_substQuadZ : ∀ (cs : PolyZ) (z : ℝ),
    evalZ (substQuadZ cs) z = (4 : ℝ) ^ (cs.length - 1) * evalZ cs ((1 + z) ^ 2 / 4)
  | [], _ => by simp [substQuadZ]
  | [c], _ => by simp [substQuadZ]
  | c :: c2 :: cs2, z => by
    have ih := evalZ_substQuadZ (c2 :: cs2) z
    rw [substQuadZ, evalZ_addZ, evalZ_scaleZ, evalZ_mulZ, ih]
    have hq : evalZ [1, 2, 1] z = (1 + z) ^ 2 := by simp; ring
    rw [hq]
    simp only [evalZ_cons, evalZ_nil, Int.cast_pow, Int.cast_ofNat, mul_zero,
      add_zero, List.length_cons, Nat.add_sub_cancel]
    have hpow : (4 : ℝ) ^ (cs2.length + 1) = (4 : ℝ) * (4 : ℝ) ^ cs2.length := by ring
    rw [hpow]; ring

/-- Helper `evalRaw` for rational-Bernstein certificate verification. -/
@[expose] def evalRaw (f : PolyZ → ℝ) (A B : ℝ) : List (ℕ × ℕ × PolyZ) → ℝ
  | [] => 0
  | (ea, eb, p) :: rest => f p * A ^ ea * B ^ eb + evalRaw f A B rest

@[simp] theorem evalRaw_nil (f : PolyZ → ℝ) (A B : ℝ) : evalRaw f A B [] = 0 := rfl

@[simp] theorem evalRaw_cons (f : PolyZ → ℝ) (A B : ℝ) (ea eb : ℕ) (p : PolyZ)
    (rest : List (ℕ × ℕ × PolyZ)) :
    evalRaw f A B ((ea, eb, p) :: rest) = f p * A ^ ea * B ^ eb + evalRaw f A B rest := rfl

/-- Helper `evalEntriesHom` for rational-Bernstein certificate verification. -/
@[expose] def evalEntriesHom (f : PolyZ → ℝ) (A_pos A_neg A_d B_pos B_neg B_d : ℝ) :
    List (ℕ × ℕ × Bool × PolyZ) → ℝ
  | [] => 0
  | (ea, eb, pos, p) :: rest =>
    f p * (if pos then A_pos else A_neg) ^ ea * A_d ^ (4 - ea) *
        (if pos then B_pos else B_neg) ^ eb * B_d ^ (4 - eb) +
      evalEntriesHom f A_pos A_neg A_d B_pos B_neg B_d rest

theorem evalEntriesHom_le_exact (f : PolyZ → ℝ)
    {A_pos A A_neg A_d B_pos B B_neg B_d : ℝ}
    (hAp : 0 ≤ A_pos) (hApA : A_pos ≤ A) (hAAn : A ≤ A_neg) (hAd : 0 ≤ A_d)
    (hBp : 0 ≤ B_pos) (hBpB : B_pos ≤ B) (hBBn : B ≤ B_neg) (hBd : 0 ≤ B_d) :
    ∀ es : List (ℕ × ℕ × Bool × PolyZ),
      (∀ e ∈ es, (e.2.2.1 = true → 0 ≤ f e.2.2.2) ∧ (e.2.2.1 = false → f e.2.2.2 ≤ 0)) →
      evalEntriesHom f A_pos A_neg A_d B_pos B_neg B_d es ≤
        evalEntriesHom f A A A_d B B B_d es
  | [], _ => le_rfl
  | (ea, eb, pos, p) :: rest, h => by
    have hhead := h (ea, eb, pos, p) List.mem_cons_self
    have ih := evalEntriesHom_le_exact f hAp hApA hAAn hAd hBp hBpB hBBn hBd rest
      fun e he ↦ h e (List.mem_cons_of_mem _ he)
    dsimp only [evalEntriesHom]
    have hA_nn : 0 ≤ A := hAp.trans hApA
    have hB_nn : 0 ≤ B := hBp.trans hBpB
    have hterm : f p * (if pos then A_pos else A_neg) ^ ea * A_d ^ (4 - ea) *
        (if pos then B_pos else B_neg) ^ eb * B_d ^ (4 - eb) ≤
        f p * A ^ ea * A_d ^ (4 - ea) * B ^ eb * B_d ^ (4 - eb) := by
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfp : f p ≤ 0 := hhead.2 rfl
        have hpowA : A ^ ea ≤ A_neg ^ ea := pow_le_pow_left₀ hA_nn hAAn ea
        have hpowB : B ^ eb ≤ B_neg ^ eb := pow_le_pow_left₀ hB_nn hBBn eb
        have hAn : 0 ≤ A_neg := hA_nn.trans hAAn
        have hBn : 0 ≤ B_neg := hB_nn.trans hBBn
        have hprod : A ^ ea * A_d ^ (4 - ea) * B ^ eb * B_d ^ (4 - eb) ≤
            A_neg ^ ea * A_d ^ (4 - ea) * B_neg ^ eb * B_d ^ (4 - eb) := by
          have ha : 0 ≤ A_d ^ (4 - ea) := pow_nonneg hAd _
          have hb : 0 ≤ B_d ^ (4 - eb) := pow_nonneg hBd _
          gcongr
        nlinarith [mul_le_mul_of_nonpos_left hprod hfp]
      · simp only [↓reduceIte]
        have hfp : 0 ≤ f p := hhead.1 rfl
        have hpowA : A_pos ^ ea ≤ A ^ ea := pow_le_pow_left₀ hAp hApA ea
        have hpowB : B_pos ^ eb ≤ B ^ eb := pow_le_pow_left₀ hBp hBpB eb
        have hprod : A_pos ^ ea * A_d ^ (4 - ea) * B_pos ^ eb * B_d ^ (4 - eb) ≤
            A ^ ea * A_d ^ (4 - ea) * B ^ eb * B_d ^ (4 - eb) := by
          have ha : 0 ≤ A_d ^ (4 - ea) := pow_nonneg hAd _
          have hb : 0 ≤ B_d ^ (4 - eb) := pow_nonneg hBd _
          gcongr
        nlinarith [mul_le_mul_of_nonneg_left hprod hfp]
    simp only [ite_self] at *; linarith

/-- Helper `collapseEntries` for rational-Bernstein certificate verification. -/
@[expose] def collapseEntries : List (ℕ × ℕ × Bool × PolyZ) → List (ℕ × ℕ × PolyZ)
  | [] => []
  | [(ea, eb, _, p)] => [(ea, eb, p)]
  | (ea1, eb1, _, p1) :: (ea2, eb2, b2, p2) :: rest =>
    if ea1 = ea2 ∧ eb1 = eb2 then (ea1, eb1, addZ p1 p2) :: collapseEntries rest
    else (ea1, eb1, p1) :: collapseEntries ((ea2, eb2, b2, p2) :: rest)

theorem evalRaw_collapseEntries (f : PolyZ → ℝ) (hf : ∀ p q, f (addZ p q) = f p + f q)
    (A Ad B Bd : ℝ) : ∀ es : List (ℕ × ℕ × Bool × PolyZ),
    (∀ e ∈ es, e.1 ≤ 4 ∧ e.2.1 ≤ 4) →
    evalEntriesHom f (Ad * A) (Ad * A) Ad (Bd * B) (Bd * B) Bd es =
      Ad ^ 4 * Bd ^ 4 * evalRaw f A B (collapseEntries es)
  | [], _ => by simp [evalEntriesHom, collapseEntries]
  | [(ea, eb, pos, p)], h => by
    have hdeg := h (ea, eb, pos, p) List.mem_cons_self
    dsimp only [evalEntriesHom, collapseEntries, evalRaw]
    have hA : Ad ^ ea * Ad ^ (4 - ea) = Ad ^ 4 := by
      rw [← pow_add, Nat.add_sub_cancel' hdeg.1]
    have hB : Bd ^ eb * Bd ^ (4 - eb) = Bd ^ 4 := by
      rw [← pow_add, Nat.add_sub_cancel' hdeg.2]
    cases pos <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      calc f p * (Ad * A) ^ ea * Ad ^ (4 - ea) * (Bd * B) ^ eb * Bd ^ (4 - eb) + 0
          = f p * A ^ ea * B ^ eb * (Ad ^ ea * Ad ^ (4 - ea)) * (Bd ^ eb * Bd ^ (4 - eb)) := by
            simp only [mul_pow]; ring
        _ = Ad ^ 4 * Bd ^ 4 * (f p * A ^ ea * B ^ eb + 0) := by rw [hA, hB]; ring
  | (ea1, eb1, pos1, p1) :: (ea2, eb2, pos2, p2) :: rest, h => by
    have hd1 := h (ea1, eb1, pos1, p1) List.mem_cons_self
    have hd2 := h (ea2, eb2, pos2, p2) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hA1 : Ad ^ ea1 * Ad ^ (4 - ea1) = Ad ^ 4 := by
      rw [← pow_add, Nat.add_sub_cancel' hd1.1]
    have hB1 : Bd ^ eb1 * Bd ^ (4 - eb1) = Bd ^ 4 := by
      rw [← pow_add, Nat.add_sub_cancel' hd1.2]
    by_cases heq : ea1 = ea2 ∧ eb1 = eb2
    · obtain ⟨rfl, rfl⟩ := heq
      have ih := evalRaw_collapseEntries f hf A Ad B Bd rest
        fun e he ↦ h e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
      dsimp only [collapseEntries]
      simp only [and_self, ↓reduceIte, evalRaw, mul_add, hf]
      dsimp only [evalEntriesHom]
      rw [ih]
      have ht1 : ∀ b : Bool, ∀ q : PolyZ,
          f q * (if b then Ad * A else Ad * A) ^ ea1 * Ad ^ (4 - ea1) *
            (if b then Bd * B else Bd * B) ^ eb1 * Bd ^ (4 - eb1) =
          Ad ^ 4 * Bd ^ 4 * (f q * A ^ ea1 * B ^ eb1) := fun b q ↦ by
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          calc f q * (Ad * A) ^ ea1 * Ad ^ (4 - ea1) * (Bd * B) ^ eb1 * Bd ^ (4 - eb1)
              = f q * A ^ ea1 * B ^ eb1 * (Ad ^ ea1 * Ad ^ (4 - ea1)) *
                  (Bd ^ eb1 * Bd ^ (4 - eb1)) := by simp only [mul_pow]; ring
            _ = Ad ^ 4 * Bd ^ 4 * (f q * A ^ ea1 * B ^ eb1) := by rw [hA1, hB1]; ring
      rw [ht1 pos1 p1, ht1 pos2 p2]
      ring
    · have ih := evalRaw_collapseEntries f hf A Ad B Bd ((ea2, eb2, pos2, p2) :: rest)
        fun e he ↦ h e (List.mem_cons_of_mem _ he)
      dsimp only [collapseEntries]
      rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' heq), evalRaw, mul_add]
      dsimp only [evalEntriesHom] at ih ⊢
      rw [ih]
      have ht1 : f p1 * (if pos1 then Ad * A else Ad * A) ^ ea1 * Ad ^ (4 - ea1) *
            (if pos1 then Bd * B else Bd * B) ^ eb1 * Bd ^ (4 - eb1) =
          Ad ^ 4 * Bd ^ 4 * (f p1 * A ^ ea1 * B ^ eb1) := by
        cases pos1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          calc f p1 * (Ad * A) ^ ea1 * Ad ^ (4 - ea1) * (Bd * B) ^ eb1 * Bd ^ (4 - eb1)
              = f p1 * A ^ ea1 * B ^ eb1 * (Ad ^ ea1 * Ad ^ (4 - ea1)) *
                  (Bd ^ eb1 * Bd ^ (4 - eb1)) := by simp only [mul_pow]; ring
            _ = Ad ^ 4 * Bd ^ 4 * (f p1 * A ^ ea1 * B ^ eb1) := by rw [hA1, hB1]; ring
      rw [ht1]

/-- Helper `polyEntriesHom` for rational-Bernstein certificate verification. -/
@[expose] def polyEntriesHom (x_pos x_neg x_d q_pos q_neg q_d : PolyZ) (lift : PolyZ → PolyZ) :
    List (ℕ × ℕ × Bool × PolyZ) → PolyZ
  | [] => []
  | (ea, eb, pos, p) :: rest =>
    addZ (mulZ (lift p)
      (mulZ (mulZ (powZ (if pos then x_pos else x_neg) ea) (powZ x_d (4 - ea)))
        (mulZ (powZ (if pos then q_pos else q_neg) eb) (powZ q_d (4 - eb)))))
      (polyEntriesHom x_pos x_neg x_d q_pos q_neg q_d lift rest)

theorem evalZ_polyEntriesHom (x_pos x_neg x_d q_pos q_neg q_d : PolyZ) (lift : PolyZ → PolyZ)
    (f : PolyZ → ℝ) (z : ℝ) (hlift : ∀ p, evalZ (lift p) z = f p) :
    ∀ es : List (ℕ × ℕ × Bool × PolyZ),
    evalZ (polyEntriesHom x_pos x_neg x_d q_pos q_neg q_d lift es) z =
      evalEntriesHom f (evalZ x_pos z) (evalZ x_neg z) (evalZ x_d z)
        (evalZ q_pos z) (evalZ q_neg z) (evalZ q_d z) es
  | [] => rfl
  | (ea, eb, pos, p) :: rest => by
    rw [polyEntriesHom, evalZ_addZ, evalZ_mulZ, evalZ_mulZ, evalZ_mulZ, evalZ_mulZ,
      evalZ_powZ, evalZ_powZ, evalZ_powZ, evalZ_powZ, hlift,
      evalZ_polyEntriesHom x_pos x_neg x_d q_pos q_neg q_d lift f z hlift rest]
    dsimp only [evalEntriesHom]
    cases pos <;> simp [mul_assoc]

end PolyCertHelpers

/-! ### Section 2: `num_dW` Identity and Four Rational-Bernstein Certificates -/

section NumDWCertificates

/-- Degree-0 `X`-coefficient of `numDW`. -/
def numDWX0 (u Y : ℝ) : ℝ :=
    4 * Y ^ 3 + 4 * Y ^ 4 - 20 * u * Y ^ 3 - 20 * u * Y ^ 4 + 40 * u ^ 2 * Y ^ 3
      + 40 * u ^ 2 * Y ^ 4 - 40 * u ^ 3 * Y ^ 3 - 40 * u ^ 3 * Y ^ 4 + 20 * u ^ 4 * Y ^ 3
      + 20 * u ^ 4 * Y ^ 4 - 4 * u ^ 5 * Y ^ 3 - 4 * u ^ 5 * Y ^ 4

/-- Degree-1 `X`-coefficient of `numDW`. -/
def numDWX1 (u Y : ℝ) : ℝ :=
    -6 * Y ^ 3 - Y ^ 4 + 12 * u * Y ^ 2 + 34 * u * Y ^ 3 + 3 * u * Y ^ 4 - 48 * u ^ 2 * Y ^ 2
      - 76 * u ^ 2 * Y ^ 3 - 2 * u ^ 2 * Y ^ 4 + 72 * u ^ 3 * Y ^ 2 + 84 * u ^ 3 * Y ^ 3
      - 2 * u ^ 3 * Y ^ 4 - 48 * u ^ 4 * Y ^ 2 - 46 * u ^ 4 * Y ^ 3 + 3 * u ^ 4 * Y ^ 4
      + 12 * u ^ 5 * Y ^ 2 + 10 * u ^ 5 * Y ^ 3 - u ^ 5 * Y ^ 4

/-- Degree-2 `X`-coefficient of `numDW`. -/
def numDWX2 (u Y : ℝ) : ℝ :=
    Y ^ 3 - 13 * u * Y ^ 2 - 7 * u * Y ^ 3 - 2 * u * Y ^ 4 + 12 * u ^ 2 * Y + 45 * u ^ 2 * Y ^ 2
      + 12 * u ^ 2 * Y ^ 3 + 6 * u ^ 2 * Y ^ 4 - 36 * u ^ 3 * Y - 57 * u ^ 3 * Y ^ 2
      - 4 * u ^ 3 * Y ^ 3 - 6 * u ^ 3 * Y ^ 4 + 36 * u ^ 4 * Y + 31 * u ^ 4 * Y ^ 2
      - 5 * u ^ 4 * Y ^ 3 + 2 * u ^ 4 * Y ^ 4 - 12 * u ^ 5 * Y - 6 * u ^ 5 * Y ^ 2
      + 3 * u ^ 5 * Y ^ 3

/-- Degree-3 `X`-coefficient of `numDW`. -/
def numDWX3 (u Y : ℝ) : ℝ :=
    4 * u * Y ^ 2 + 4 * u * Y ^ 3 - 8 * u ^ 2 * Y - 13 * u ^ 2 * Y ^ 2 - 12 * u ^ 2 * Y ^ 3
      + 4 * u ^ 3 + 14 * u ^ 3 * Y + 11 * u ^ 3 * Y ^ 2 + 12 * u ^ 3 * Y ^ 3 - 8 * u ^ 4
      - 4 * u ^ 4 * Y + u ^ 4 * Y ^ 2 - 4 * u ^ 4 * Y ^ 3 + 4 * u ^ 5 - 2 * u ^ 5 * Y
      - 3 * u ^ 5 * Y ^ 2

/-- Degree-4 `X`-coefficient of `numDW`. -/
def numDWX4 (u Y : ℝ) : ℝ :=
    -2 * u * Y ^ 2 + 3 * u ^ 2 * Y + 6 * u ^ 2 * Y ^ 2 - u ^ 3 - 5 * u ^ 3 * Y - 6 * u ^ 3 * Y ^ 2
      - u ^ 4 + u ^ 4 * Y + 2 * u ^ 4 * Y ^ 2 + 2 * u ^ 5 + u ^ 5 * Y

/-- Helper `numDW` for rational-Bernstein certificate verification. -/
def numDW (u X Y : ℝ) : ℝ :=
  numDWX0 u Y + X * numDWX1 u Y + X ^ 2 * numDWX2 u Y +
    X ^ 3 * numDWX3 u Y + X ^ 4 * numDWX4 u Y

theorem deriv_alg_id (u X Y : ℝ) :
    let H := u * X + (1 - u) * Y
    let a := (1 - u) * Y * (1 + Y) + X * (u - (1 - u) * Y)
    let dH := u * (1 - u) * (X - Y)
    let da :=
      Y - u * Y - u * Y ^ 2 + u * X * Y + u ^ 2 * Y ^ 2 - u ^ 2 * X * Y
    let numW := (1 - u) * H ^ 2 - u * X ^ 2 * a
    let denW := u * X ^ 4 * a
    let dnumW := -u * (1 - u) * H ^ 2 + 2 * (1 - u) * H * dH -
      u * (1 - u) * X ^ 2 * a + 2 * u * (1 - u) * X * a - u * X ^ 2 * da
    let ddenW := u * (1 - u) * X ^ 4 * a - 4 * u * (1 - u) * X ^ 3 * a + u * X ^ 4 * da
    dnumW * denW - numW * ddenW = u * X ^ 3 * numDW u X Y := by
  dsimp only [numDW, numDWX0, numDWX1, numDWX2, numDWX3, numDWX4]
  ring

/-- Helper `rawGrpXq` for rational-Bernstein certificate verification. -/
@[expose] def rawGrpXq : List (ℕ × ℕ × PolyZ) :=
  [(0, 0, [0, 0, 0, 4, -16, 20, 0, -20, 16, -4]), (0, 1, [0, 0, 12, -44, 40, 40, -100, 68, -16]),
   (0, 2, [0, 12, -36, 0, 120, -180, 108, -24]), (0, 3, [4, -4, -40, 120, -140, 76, -16]),
   (0, 4, [4, -20, 40, -40, 20, -4]), (1, 0, [0, 0, 0, 6, -15, -1, 34, -36, 13, -1]),
   (1, 1, [0, 0, 6, 2, -72, 148, -122, 42, -4]), (1, 2, [0, -6, 48, -138, 192, -138, 48, -6]),
   (1, 3, [-6, 30, -64, 76, -54, 22, -4]), (1, 4, [-1, 3, -2, -2, 3, -1]),
   (2, 0, [0, 0, 0, 0, 2, -11, 21, -17, 5]), (2, 1, [0, 0, -11, 33, -50, 62, -51, 17]),
   (2, 2, [0, -10, 24, -33, 55, -57, 21]), (2, 3, [1, -7, 4, 20, -29, 11]),
   (2, 4, [0, -2, 6, -6, 2]), (3, 0, [0, 0, 0, 0, -3, -1, 11, -7]),
   (3, 1, [0, 0, 0, 0, -18, 36, -18]), (3, 2, [0, 4, -1, -25, 37, -15]),
   (3, 3, [0, 4, -12, 12, -4]), (4, 0, [0, 0, 0, 0, 0, -3, 3]), (4, 1, [0, 0, -1, 7, -11, 5]),
   (4, 2, [0, -2, 6, -6, 2])]

/-- Helper `rawGrpYp` for rational-Bernstein certificate verification. -/
@[expose] def rawGrpYp : List (ℕ × ℕ × PolyZ) :=
  [(0, 0, [0, 0, 0, 0, 0, 1, -1, -3, 5, -2]), (0, 1, [0, 0, 0, 0, 0, 8, -24, 24, -8]),
   (0, 2, [0, 0, 0, -6, 30, -54, 42, -12]), (0, 3, [0, 0, -8, 32, -48, 32, -8]),
   (0, 4, [0, -3, 11, -15, 9, -2]), (1, 0, [0, 0, 0, 0, 0, 2, 2, -11, 8, -1]),
   (1, 1, [0, 0, 0, 0, -6, 34, -54, 30, -4]), (1, 2, [0, 0, 0, -18, 66, -84, 42, -6]),
   (1, 3, [0, 0, -10, 38, -50, 26, -4]), (1, 4, [0, 0, 4, -9, 6, -1]),
   (2, 0, [0, 0, 0, 0, 0, 1, 4, -10, 5]), (2, 1, [0, 0, 0, 0, -14, 35, -38, 17]),
   (2, 2, [0, 0, 0, -19, 46, -48, 21]), (2, 3, [0, 0, -4, 15, -22, 11]), (2, 4, [0, 0, 0, -2, 2]),
   (3, 0, [0, 0, 0, 0, 0, 2, 4, -7]), (3, 1, [0, 0, 0, 0, -8, 22, -18]),
   (3, 2, [0, 0, 0, -6, 22, -15]), (3, 3, [0, 0, 0, 4, -4]), (4, 0, [0, 0, 0, 0, 0, 0, 3]),
   (4, 1, [0, 0, 0, 0, -6, 5]), (4, 2, [0, 0, 0, -2, 2])]

theorem numDW_eq_evalRaw_Xq (u X q : ℝ) :
    numDW u X (u + q) = evalRaw (fun p ↦ evalZ p u) X q rawGrpXq := by
  dsimp only [numDW, numDWX0, numDWX1, numDWX2, numDWX3, numDWX4, rawGrpXq, evalRaw]
  simp only [evalZ_nil, evalZ_cons]
  ring

theorem numDW_eq_evalRaw_Yp (t Y p : ℝ) :
    numDW (1 - t) (t + p) Y = evalRaw (fun c ↦ evalZ c t) Y p rawGrpYp := by
  dsimp only [numDW, numDWX0, numDWX1, numDWX2, numDWX3, numDWX4, rawGrpYp, evalRaw]
  simp only [evalZ_nil, evalZ_cons]
  ring

/-- Helper `entries1` for rational-Bernstein certificate verification. -/
@[expose] def entries1 : List (ℕ × ℕ × Bool × PolyZ) :=
  [(0, 0, true, [0, 0, 0, 4, -16, 20, 0, -20, 16, -4]),
   (0, 1, true, [0, 0, 12, -44, 40, 40, -100, 68, -16]),
   (0, 2, true, [0, 12, -36, 0, 120, -180, 108, -24]),
   (0, 3, true, [4, -4, -40, 120, -140, 76, -16]), (0, 4, true, [4, -20, 40, -40, 20, -4]),
   (1, 0, true, [0, 0, 0, 6, -15, -1, 34, -36, 13, -1]),
   (1, 1, true, [0, 0, 6, 2, -72, 148, -122, 42, -4]),
   (1, 2, false, [0, -6, 48, -138, 192, -138, 48, -6]),
   (1, 3, false, [-6, 30, -64, 76, -54, 22, -4]), (1, 4, false, [-1, 3, -2, -2, 3, -1]),
   (2, 0, true, [0, 0, 0, 0, 2, -11, 21, -17, 5]),
   (2, 1, false, [0, 0, -11, 33, -50, 62, -51, 17]), (2, 2, false, [0, -10, 24, -33, 55, -57, 21]),
   (2, 3, true, [1, 0, 4, 20, 0, 11]), (2, 3, false, [0, -7, 0, 0, -29]),
   (2, 4, false, [0, -2, 6, -6, 2]), (3, 0, false, [0, 0, 0, 0, -3, -1, 11, -7]),
   (3, 1, false, [0, 0, 0, 0, -18, 36, -18]), (3, 2, true, [0, 4, -1, -25, 37, -15]),
   (3, 3, true, [0, 4, -12, 12, -4]), (4, 0, false, [0, 0, 0, 0, 0, -3, 3]),
   (4, 1, true, [0, 0, 0, 7, 0, 5]), (4, 1, false, [0, 0, -1, 0, -11]),
   (4, 2, false, [0, -2, 6, -6, 2])]

/-- Helper `entries1Modes` for rational-Bernstein certificate verification. -/
@[expose] def entries1Modes : List Bool :=
  [true, true, true, true, true, true, true, true, true, true, true, true, true, false, false,
   true, true, true, true, true, true, false, false, true]

/-- Helper `r1Poly` for rational-Bernstein certificate verification. -/
@[expose] def r1Poly : PolyZ :=
  [2686976, 2883584, -8142848, -9240576, 11329536, -8093696, -26732544, 56636416, 1022832640,
   -3873913856, 5557219328, -3751316032, 1045845760, 118877376, -126707008, 40580480, 485347584,
   -2480655488, 3987669120, -3031555490, 1270482040, -377758762, -38855368, 406148464, -422149632,
   150902464, 45736488, -116707778, 67670680, 22410694, -7724688, -36315440, 24013568, 5518384,
   -7027120, -480070, 2489448, -2990014, -1817576, -281792, 615936, 339088, 18824, 80874, 100744,
   29282]

private def bs1 : List ℤ :=
  [287524984020501749275728826583118589269573632, 13159026707697876225563408143446908258034319360,
   293902879245311920917981818367908759021968834560,
   4269003713483012141386922365116266654060573081600,
   45342536312064305312073359693428632911967460843520,
   375422265573022531786725130339162807540805489451008,
   2522518800663976308696001650469192610692933954529280,
   14138562562421703270535910669975829682935396348410880,
   67436201007888360741878422679699866597722046639206400,
   277859572237647818724613997666870546914387264836597760,
   1000612485105788630139726049751491159436941218376845312,
   3178540593204610045482520773162889624917135055451698880,
   8973072728734980378411758087549305612428839142581796480,
   22648290113256724295097767680459245150744094423395888000,
   51364831957015251159991156554721473459929433799134781760,
   105100734087964045498540167343929540848298445967606954048,
   194676446734308565233125586535562863357824385306479882560,
   327327648816297448343365894660334637395840242142769165760,
   500703767880729898956703893859390622098947195503959083200,
   698035167710635550398283605471082166806606722274317398470,
   888106411111854736381403425056649846557153913752402934052,
   1032229356395358337742798050777582068503234023906614411700,
   1096713436965041408291892922332249622851381639631561468200,
   1065502759267111917340495152445081090721608779194139170500,
   946581435647322394629504953273227196085311348267391422400,
   768702352888754254961332095271893395865954300682467715032,
   570245469608825122761512146481230775410874615181456158160,
   386026744204230554633741105172756448705903787288856749360,
   238122690519188789324055438325732012378607517056247705600,
   133596619475933978725455383339194164333289300234824593120,
   68008992207414935433338589714992856668976435882409211008,
   31320304734658173312468466110465927525859349709367644480,
   13001439848881621461037812683740566477711409112667910080,
   4843158188386324768726494108651397218453949380422030400,
   1610200014033646054240846431518456133181022208731500160,
   474643139969800113173919895402853269895505264900771712,
   123044335319484892429721826947546598852696359915591680,
   27771368795201165477903432021397732567991737186945280,
   5388905906819785517610343848020768205787399066496000,
   884656291873318511241986321099369815927590181391360,
   120288972323264048579413973764011664030705306165248,
   13161232936151050137153341676441088423264252149760,
   1111327299354830192343925326160447376279428136960,
   67812199214999772374284814986915989579608883200, 2653835569104986909906670340646602516851589120,
   49857428573267643489142659509130833745149952]

/-- Helper `entries2` for rational-Bernstein certificate verification. -/
@[expose] def entries2 : List (ℕ × ℕ × Bool × PolyZ) :=
  [(0, 0, true,
    [6952563834576048695640060, 21321195759366549333296184, -6643560997483779864722724,
     -84872779254676505558628288, -60083884990163383789482000, 108265438477513449647333280,
     157545668718969360237335088, -14374354199551468578969408, -140619179976026189832641016,
     -74046235406925160593894960, 31873070418591433114991880, 51180025462097267106012096,
     18746172116930975742318384, -4165816025984661276070752, -6981175208380888402206480,
     -3204473866142047135439040, -783951642252607959919908, -103000945697422943639112,
     -5722274760967941313284]),
   (0, 1, true,
    [88992817082573423304192768, 103824953263002327188224896, -353499245633555542569432384,
     -491108509085312595271286016, 451281476748975723730829376, 890843734787489103652053120,
     -59786326702593050841191232, -730253815895684798636050944, -318524702294519485262640576,
     200874733209018611861521536, 235208381774826259741225536, 56764965628801977827777280,
     -34150535773456673757678912, -29481159568506833646039168, -9430308806075167284292032,
     -1464902338807792976200704, -91556396175487061012544]),
   (0, 2, true,
    [400467676871580404868867456, -266978451247720269912578304, -1379388664779888061214987904,
     533956902495440539825156608, 1962786021210091613986918272, -36256332885492876160967424,
     -1434322502485180297822514304, -558127791085769123932468224, 454302837822766796744243328,
     416398489806115153485050112, 36805671262545798527042688, -81302079803832510179139072,
     -40101701524863332723494272, -7690737278740913125053696, -549338377052922366075264]),
   (0, 3, true,
    [711942536660587386433542144, -1661199252208037235011598336, -39552363147810410357419008,
     1845776946897819150012887040, 373550096395987208931179520, -1412165854610712429057478656,
     -547873474714114573099063296, 539084060681267815241859072, 322278514537714454764154880,
     -43947070164233789286021120, -68850409923966269881433088, -17578828065693515714408448,
     -1464902338807792976200704]),
   (0, 4, true,
    [355971268330293693216771072, -1186570894434312310722570240, 988809078695260258935475200,
     527364841970805471432253440, -834994333120441996434401280, -134771015170316953810464768,
     278331444373480665478133760, 58596093552311719048028160, -36622558470194824405017600,
     -14649023388077929762007040, -1464902338807792976200704]),
   (1, 0, true,
    [15179764372157706318814131, 58478786919711876251105838, 34801444527516777082064967,
     -145918006404682503488742000, -240615931423940964282278916, 16583152257285093925897032,
     313986938409071907801206364, 223191604776793582983329136, -77259292685208659641303926,
     -187021106012715225942060972, -86632378743674147512463118, 16823487797245747461054960,
     36960172681091932942501356, 17864941803741912780072648, 3725200869390129794947884,
     22889099043871765253136, -144487437714440518160421, -25750236424355735909778,
     -1430568690241985328321]),
   (1, 1, true,
    [90846834105127036289696784, 210121929222742805023788480, -147085350455919963516651936,
     -725675996086910445585423744, -292843133167295364648621984, 800660684554634348554697280,
     823412449004242883216314464, -148687587388990987084371456, -603173538004108757950639872,
     -252604097048168801333608896, 95996881389998183471652384, 115910397558166619241880704,
     34654095952421852593247904, 640894773228409427087808, -1785349725421997689744608,
     -366225584701948244050176, -22889099043871765253136]),
   (1, 2, true,
    [0, 0, 4098613631191853773287544704, -33612916615114213735413253632,
     168511744514492147483051533056, -595901030343097469720291476992,
     1430405536744000610378275646592, -2054574848556669511485019450368,
     598786074115916150887308974592, 4659200685855842172584083596288,
     -11958034369786999696968557533056, 15680644429529063622721677931008,
     -12375416489686089548524926356736, 5601353489912872483417795502592,
     -1126709559408742113245606960256]),
   (1, 2, false,
    [-11124102135321677913024096, 318890927879221433506690752, -4161650209958676614794681248,
     32543354794992173888664714624, -168403112850429932085160149600,
     597269706909524825795367997248, -1430303771809651556509960203936,
     2053769518495909927296353113344, -599016109561307062128102991392,
     -4659014185476832705440801044160, 11958136409390537277298056013344,
     -15680641682837178358109847554688, 12375408386945028017920026746592,
     -5601355412597192168646076766016, 1126709422074147850015015441440]),
   (1, 3, false,
    [-563621174856298347593220864, 1740303978503658055726436352, -1384332710173364362509665280,
     -637232517381389944647306240, 1153244366226435020514004224, -17578828065693515714408448,
     -416032264221413205240999936, 43947070164233789286021120, 102176938131843560089999104, 0,
     -16113925726885722738207744, -4394707016423378928602112, -366225584701948244050176]),
   (1, 4, false,
    [-148321361804289038840321280, 336195086756388488038061568, -69216635508668218125483264,
     -219735350821168946430105600, 8056962863442861369103872, 83499433312044199643440128,
     34425204961983134940716544, -8789414032846757857204224, -12085444295164292053655808,
     -3662255847019482440501760, -366225584701948244050176]),
   (2, 0, true,
    [463504255638403246376004, 1236011348369075323669344, -4326039719291763632842704,
     -21973535082116894643010560, -26597133088978991224144032, 17624606263781259244914720,
     73222227841345777044782064, 54659168516765775424488768, -26906135926071260055061368,
     -68987744518229500472951904, -37515233332905823249889904, 7414875851363694721980974494080,
     -67874600264331607240733262773568, 252592877486461566618486915908832,
     -476254429816688548612238028372912, 453828406263532899646130672742720,
     -174495672372300815017156597817580]),
   (2, 0, false,
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7414869442415962437886703616000,
     67874618850280030864606648320000, -252592866911697808349731368960000,
     476254432860938721447182807040000, -453828405805750918768695367680000,
     174495672400912188821996304384000]),
   (2, 1, false,
    [-119275095117615768734091696, -280574576079780098472941088, 51706474740106317706834224,
     573417709247075463121563072, 361945323180744223947839568, -138753718403950640964510432,
     -235231270873870131506478672, -223946945045241351236682624, -194305561783427415233871504,
     -21195305714625254624403936, 104030955154397173075503120, 85605230424080402046728640,
     30740060015919780734961648, 5447605572441480130246368, 389114683745820009303312]),
   (2, 2, false,
    [-506764652831320882704431040, -326306995969435885448706816, 980569003039466423444346240,
     812654572453623153547340544, -130101638965367113698825024, -386001766275853449228885504,
     -544577444451797038902611712, -337659989095196281014262272, 92929742118119366927732160,
     214241967050639722769352960, 106022306771214016652525952, 23072211836222739375161088,
     1922684319685228281263424]),
   (2, 3, false,
    [-108768998656478628482902272, -533956902495440539825156608, 655910022201189305093865216,
     823275114409979652624795648, -276134090865268976013832704, -660670954802314632266517504,
     -226327411345804014823008768, 143560429203163711667668992, 138799496602038384495016704,
     40284814317214306845519360, 4028481431721430684551936]),
   (2, 4, false,
    [-79104726295620820714838016, 0, 210945936788322188572901376, 23438437420924687619211264,
     -181647890012166329048887296, -46876874841849375238422528, 46876874841849375238422528,
     23438437420924687619211264, 2929804677615585952401408]),
   (3, 0, false,
    [-3914035936502071858286256, -28977599389541654810470176, -87642360238984989154257744,
     -126805608703049579502373440, -46396203761928068168106672, 138479049215424179781472800,
     249468290479158369493929264, 168646881755247166385106048, -3502032153712380083729808,
     -102863611103159713047593184, -94280198961707801077667184, -46235980068620965811334720,
     -13573235733015956795109648, -2243131706299432994807328, -160223693307102356771952]),
   (3, 1, false,
    [-14832136180428903884032128, -98880907869526025893547520, -253794330198450133126771968,
     -257090360460767667323223552, 107120983525319861384676480, 540548963020075608218059776,
     507588660396900266253543936, 65920605246350683929031680, -248850284804973831832094592,
     -230722118362227393751610880, -95584877607208491697095936, -19776181573905205178709504,
     -1648015131158767098225792]),
   (3, 2, true,
    [253794330198450133126771968, 156012099083029951965374976, -692532580671384129498882816,
     -647486833753044495480711168, 419694520068432687681501696, 772003532551706898457771008,
     217537997312957256965804544, -225594960176400118334908416, -193000883137926724614442752,
     -54933837705292236607526400, -5493383770529223660752640]),
   (3, 3, true,
    [158209452591241641429676032, 0, -421891873576644377145802752, -46876874841849375238422528,
     363295780024332658097774592, 93753749683698750476845056, -93753749683698750476845056,
     -46876874841849375238422528, -5859609355231171904802816]),
   (4, 0, false,
    [-824007565579383549112896, -7690737278740913125053696, -31312287492016574866290048,
     -71413989016879907589784320, -94760870041629108147983040, -59328544721715615536128512,
     23072211836222739375161088, 85696786820255889107741184, 86520794385835272656854080,
     49440453934763012946773760, 17029489688640593348333184, 3296030262317534196451584,
     274669188526461183037632]),
   (4, 1, true,
    [3296030262317534196451584, 41749716656022099821720064, 105839193978863042530500864,
     43947070164233789286021120, -151617392066606573036772864, -194832011061436465834693632,
     -25635790929136377083512320, 90823945006083164524443648, 66286830831052632173081856,
     18311279235097412202508800, 1831127923509741220250880]),
   (4, 2, false,
    [-79104726295620820714838016, 0, 210945936788322188572901376, 23438437420924687619211264,
     -181647890012166329048887296, -46876874841849375238422528, 46876874841849375238422528,
     23438437420924687619211264, 2929804677615585952401408])]

/-- Helper `r2Poly` for rational-Bernstein certificate verification. -/
@[expose] def r2Poly : PolyZ :=
  [525225066693472232005222159964988196343040, 4918445820428957385379883485737938761416192,
   17475832403539934169205821679872858927721728, 21748898610970993658177106089289363975702528,
   -40946184765045418353639767729279538027941376, -209721797431665098746903549546975714336840704,
   -325691536818969450521753522433394578180318720, -1799088133767842397528288763757806019180544,
   731778315829486762529700983960318232342017280, 867927845408563198683536572718337911290873344,
   146579192179823103752578074163239250982202624, -24113481696992121468997019410584047197171703808,
   212124632436152738752442027610156549618645743616,
   -626888255357195339824503699320215871867895238656,
   268191931545839074253658216308032770312887457792,
   2122791512304040500891543008999555808626425602048,
   -3343789630020177025932490626533638147766348539392,
   -1948519689622049934635494273113502169154413503488,
   7195359359055587953217482626397917415613695277568,
   -634283251527238479592409727652456761401958174720,
   -7704908918068224530168103464473281681551584343040,
   2230424841205386242545773145730524147778730448896,
   5019825119964677532649221990032319758017852898304,
   -1447377494875537239037746493188266798927520141312,
   -2166262882687555945981370004394696419221582016000,
   290067815344646557203188306786051351047811472384,
   594061885894090118050565230367809784946403975680,
   70182593294347464195688490000406912616865931264,
   -66945923215480897068420416814250860830089414656,
   -31128065589471490070482850360840948801012453376,
   -7782273888403638305346372955624296005802584064,
   -1767710673232820904732248230966438747928027136, -393705237047788299071383828761314559644059392,
   -71050418146500761367824123806129248676305408, -9267279006410945172820026604521089654277888,
   -834979246714910631242772254420527460530176, -49317904053272576184939652371748492488192,
   -1713588251742658364165722026568684477440, -26442796666715950160174951885310051840,
   3594355235824928979352306162452480, 141269401416220203775660049832192,
   3549012304169115408373052677632, 42687620378443789274732564736]

private def bs2 : List ℤ :=
  [163856293039493544832840956920979184911398740133169231328366245277528267848960,
   7539574880527475228411556238064436749264172795780528968654668431286387454564352,
   169043688868434390725684929097655712865955453576372222527830734774421066100327424,
   2460900499276829468544653839929816270584158070944616520894018671500720421007433728,
   26152044553811347024686152114560432285858925361158277107034067258432499925520232448,
   216255680067218242482672386131372915422398677225805220702019417871990562499833004032,
   1448426437043331123822406052078950498244925498048318663429275251204902092713141321728,
   8076004122755268734568680908723018273464829531417328058440629973504149542422325362688,
   38236010393631695514907614759828829548840118743781257980658550815145048317169973723136,
   156024435946001864230089687574752686356779319620136815797094614391683716423176793620480,
   555082178429980013467751424533629379358794257489969075434728116497270591721484283543552,
   1737448243318879685559279135507928872889875798830352403969805577690186286552848317546496,
   4819630249789885047137307093292662166424821013354218706888395862660037918293296498606080,
   11918252952847954896827685540473138198217447119191665155856437033018539215707102251057152,
   26398330145458418638662064033684485564474478985518636582493397886335042785198184874377216,
   52575223857959151401100331655294079376111200579231531305013126779856049241763501588873216,
   94444245187259049474379411484419811096521557115769542713431396359527817210109709263044608,
   153401386092623281756923740264861153536349838038495796617765000219746051325300092415508480,
   225719030908527588372555492131785087439961448627767033086433041361723535063668163872817152,
   301300196816380964899639705801195229602620330049779738101847799431825773229052514311077888,
   365199213648566824286911792342204798412887514953598581536217941520441397365439050234724352,
   402140466330956041993776556110679857779564750220411966252591132969016890045904021434138624,
   402327497496051393715627560373935156296928942126230310932358839608625981447962793600876544,
   365588078221695612791657761366474074962223211747843757065279345285561611773541657373310976,
   301500517000889724054643332734803734132265333601189061740730168317901353354926246984679424,
   225398153884114107945141666675509342027984702021171665538096439895391869970825534389616640,
   152495631904820040670993986145674097076179992950289272067324715089069859278088104572878848,
   93167440354757743677509979631599077386071812815233587319973340274635635032743846615187456,
   51259551655317256935330639317362438493209349922808446613619460257931862388599567763374080,
   25310783134989101608158219555463416012906134892371914462810002662356407920137733060689920,
   11169523739217425595522133136364692483507565199754471545455398474094906687401249243922432,
   4382621442662969356339853521006956230895000451458708851934100785176427914777963003904000,
   1519412834933683224515746632887995737284845956985648666584331941497677298869398216376320,
   461851497729815589415521351461776057842817134201854924106018220510986099750334567022592,
   121909951210277582512380810945359243137640847256413383035546058169277972342601982935040,
   27607018565851465448114047948870804698388422464592346058419717198626715250818075852800,
   5280332094859410235947043310002492040171116228876945178488633262390575515813543936000,
   835568373141691219223035604975264350788268369693974040671365887733805993814917120000,
   106319910770128600411706945045286466261420796120976825471427792997741007313305600000,
   10436659514102687395713224287010994781966868897681055415064431364444491087872000000,
   740187077749438342874518741597826666163552257054076360341556796132782243840000000,
   33658122515146888249292275285122260200752853937699816071528733477752012800000000,
   734124985122068205381912360742937231576934016536648212522676976091136000000000]

/-- Helper `entries3` for rational-Bernstein certificate verification. -/
@[expose] def entries3 : List (ℕ × ℕ × Bool × PolyZ) :=
  [(0, 0, true,
    [162, 1404, 5022, 8736, 4312, -12048, -26488, -19552, 5580, 23944, 20628, 5472, -5160, -6608,
     -3768, -1312, -286, -36, -2]),
   (0, 1, true,
    [864, 6912, 21888, 29696, -4096, -71424, -92288, -18944, 73152, 85248, 28800, -18432, -24832,
     -12544, -3456, -512, -32]),
   (0, 2, true, [0, 0, 29376, 91392, 17088, 0, 0, 56832, 162624, 68736]),
   (0, 2, false,
    [-5184, -10368, 0, 0, 0, -166272, -160320, 0, 0, 0, -28608, -37632, -14784, -2688, -192]),
   (0, 3, false,
    [-41472, -55296, 138240, 215040, -138752, -307200, 2048, 184320, 66048, -30720, -25600, -6144,
     -512]),
   (0, 4, false,
    [-69120, 27648, 198144, -53248, -203776, 18432, 89088, 12288, -13824, -5120, -512]),
   (1, 0, true,
    [495, 4686, 19159, 42640, 49884, 9256, -65044, -106960, -74046, -1612, 45282, 45424, 23788,
     6888, 604, -304, -121, -18, -1]),
   (1, 1, true,
    [0, 2880, 33312, 105856, 138400, 3264, 0, 0, 0, 104640, 132960, 63360, 11104]),
   (1, 1, false,
    [-432, 0, 0, 0, 0, 0, -224224, -277504, -89664, 0, 0, 0, 0, -2240, -1440, -256, -16]),
   (1, 2, false,
    [-25056, -85824, -12576, 286080, 343584, -139968, -501792, -240384, 142176, 184128, 59808,
     -2688, -6048, -1344, -96]),
   (1, 3, false,
    [-52992, -67584, 200704, 332800, -142080, -458752, -116736, 186368, 121600, 10240, -10240,
     -3072, -256]),
   (1, 4, true,
    [34560, 87552, 768, -161792, -111104, 58368, 81408, 18432, -5376, -2560, -256]),
   (2, 0, true,
    [372, 3712, 16256, 40000, 56720, 34304, -30016, -86848, -84840, -32640, 17152, 32192, 22096,
     8960, 2240, 320, 20]),
   (2, 1, false,
    [-7536, -50464, -133968, -163648, -53488, 73504, 49840, -32128, 1840, 99104, 120720, 69824,
     22320, 3808, 272]),
   (2, 2, false,
    [-41664, -196864, -312704, -97536, 214720, 138752, -97536, -33280, 159424, 172800, 76416,
     16128, 1344]),
   (2, 3, false,
    [-23808, -45568, 24320, 43008, -129536, -183296, 22016, 157696, 104192, 28160, 2816]),
   (2, 4, false, [-6144, -32768, -65536, -49152, 20480, 65536, 49152, 16384, 2048]),
   (3, 0, true,
    [656, 6624, 29744, 76992, 122128, 107552, 7728, -120192, -186576, -162784, -94704, -37696,
     -9936, -1568, -112]),
   (3, 1, false,
    [-3712, -23040, -51968, -36352, 39040, 48128, -111104, -302080, -324992, -197120, -70400,
     -13824, -1152]),
   (3, 2, true, [0, 0, 89344, 309248, 401920, 146432]),
   (3, 2, false, [-5888, -5632, 0, 0, 0, 0, -200192, -280576, -150272, -38400, -3840]),
   (3, 3, true, [12288, 65536, 131072, 98304, -40960, -131072, -98304, -32768, -4096]),
   (4, 0, true,
    [192, 2304, 12672, 42240, 95040, 152064, 177408, 152064, 95040, 42240, 12672, 2304, 192]),
   (4, 1, false,
    [-4864, -36352, -114432, -190464, -161280, -21504, 96768, 104448, 51456, 12800, 1280]),
   (4, 2, false, [-6144, -32768, -65536, -49152, 20480, 65536, 49152, 16384, 2048])]

/-- Helper `entries3Modes` for rational-Bernstein certificate verification. -/
@[expose] def entries3Modes : List Bool :=
  [true, true, false, false, true, true, true, false, false, true, true, true, true, true, true,
   true, true, true, true, false, false, true, true, true, true]

/-- Helper `r3Poly` for rational-Bernstein certificate verification. -/
@[expose] def r3Poly : PolyZ :=
  [2167262559535104, 42442054230179840, 320195671317364736, 1298042410633396224,
   3102374789376049152, 4087601090535358464, 987022361745096704, -7058351422956503040,
   -14918712243888390144, -15449568385670709248, -7716231585335869440, 1888409943264067584,
   6900873431471292416, 6041754677879242752, 1701484046878441472, -3181118657719828480,
   -6294492206607826944, -6573110392772558848, -4678115538410373120, -2250573888999784448,
   -526250450610487296, 233745548164988928, 362931647331762176, 254014993806786560,
   128022340533551104, 50772835392946176, 16260309685764096, 4222800199286784, 883110734266368,
   146463579701248, 18811248771072, 1805605535744, 122272350208, 5236686848, 107495424]

private def bs3 : List ℤ :=
  [117285652657060794298855602201882842949943296, 4972069954455076372577176349663250180302536704,
   101463754001590486569926780119987286801002905600,
   1328954114303815178323746120250605203620213948416,
   12565593766480482412634623570668896299772812787712,
   91445902011208379634452147759185083698918141460480,
   533223602092338107284278584917686289732471281156096,
   2560404237112421674638098671163012883401150155456512,
   10325360288968533941391995311854508455162865033150464,
   35486392808393596422273971923568780308631976734097408,
   105106702634471969252492365533876641176580801534361600,
   270622635231998026717525873710579172613104008632991744,
   609793693255269627012747833492420314352670168072585216,
   1208789402961502697247341087732829105651041458163023872,
   2116390356211176731909781580771900241440121955431743488,
   3282423754742847501225767454534991391219354569801728000,
   4518849685305243038976609122427667546888478074727301120,
   5528623843400736248880434905270602793341303369454583808,
   6013747616147675971871540612979087172470523050395172864,
   5813852135579427398812884666413438197076485532402319360,
   4989848534801318245463989010120811287106220063652315136,
   3794650277360380934153052019892619788232152518238404608,
   2549648486783135723673318705759786222932038374163218432,
   1507743284067496076480926874825764403420171761537253376,
   780722495234806418445100976780043856481027377191714816,
   351658934444645192253867365750387963345898956006621184,
   136618707861552600842931536320476496925508999183335424,
   45277378664515477692739043109171301579761628842295296,
   12617001040857679901513285296213855626766969900892160,
   2899287312028692081329501009134045354508757132902400,
   534709064349119355191634452720625377326997176320000,
   76055068298960842552685698817843100444839116800000,
   7828427006256248158404235072772039055822028800000,
   518732252482778793022175066565920673497088000000,
   16607100784182004378274927251470334033920000000]

/-- Helper `entries4` for rational-Bernstein certificate verification. -/
@[expose] def entries4 : List (ℕ × ℕ × Bool × PolyZ) :=
  [(0, 0, true, [0, 0, 0, 0, 0, 1, 0, 0, 5]), (0, 0, false, [0, 0, 0, 0, 0, 0, -1, -3, 0, -2]),
   (0, 1, true, [0, 0, 0, 0, 0, 8, 0, 24]), (0, 1, false, [0, 0, 0, 0, 0, 0, -24, 0, -8]),
   (0, 2, true, [0, 0, 0, 0, 30, 0, 42]), (0, 2, false, [0, 0, 0, -6, 0, -54, 0, -12]),
   (0, 3, true, [0, 0, 0, 32, 0, 32]), (0, 3, false, [0, 0, -8, 0, -48, 0, -8]),
   (0, 4, true, [0, 0, 11, 0, 9]), (0, 4, false, [0, -3, 0, -15, 0, -2]),
   (1, 0, true, [0, 0, 0, 0, 0, 2, 2, 0, 8]), (1, 0, false, [0, 0, 0, 0, 0, 0, 0, -11, 0, -1]),
   (1, 1, true, [0, 0, 0, 0, 0, 34, 0, 30]), (1, 1, false, [0, 0, 0, 0, -6, 0, -54, 0, -4]),
   (1, 2, true, [0, 0, 0, 0, 66, 0, 42]), (1, 2, false, [0, 0, 0, -18, 0, -84, 0, -6]),
   (1, 3, true, [0, 0, 0, 38, 0, 26]), (1, 3, false, [0, 0, -10, 0, -50, 0, -4]),
   (1, 4, true, [0, 0, 4, 0, 6]), (1, 4, false, [0, 0, 0, -9, 0, -1]),
   (2, 0, true, [0, 0, 0, 0, 0, 1, 4, 0, 5]), (2, 0, false, [0, 0, 0, 0, 0, 0, 0, -10]),
   (2, 1, true, [0, 0, 0, 0, 0, 35, 0, 17]), (2, 1, false, [0, 0, 0, 0, -14, 0, -38]),
   (2, 2, true, [0, 0, 0, 0, 46, 0, 21]), (2, 2, false, [0, 0, 0, -19, 0, -48]),
   (2, 3, true, [0, 0, 0, 15, 0, 11]), (2, 3, false, [0, 0, -4, 0, -22]),
   (2, 4, true, [0, 0, 0, 0, 2]), (2, 4, false, [0, 0, 0, -2]),
   (3, 0, true, [0, 0, 0, 0, 0, 2, 4]), (3, 0, false, [0, 0, 0, 0, 0, 0, 0, -7]),
   (3, 1, true, [0, 0, 0, 0, 0, 22]), (3, 1, false, [0, 0, 0, 0, -8, 0, -18]),
   (3, 2, true, [0, 0, 0, 0, 22]), (3, 2, false, [0, 0, 0, -6, 0, -15]),
   (3, 3, true, [0, 0, 0, 4]), (3, 3, false, [0, 0, 0, 0, -4]),
   (4, 0, true, [0, 0, 0, 0, 0, 0, 3]), (4, 1, true, [0, 0, 0, 0, 0, 5]),
   (4, 1, false, [0, 0, 0, 0, -6]), (4, 2, true, [0, 0, 0, 0, 2]), (4, 2, false, [0, 0, 0, -2])]

/-- Helper `r4Poly` for rational-Bernstein certificate verification. -/
@[expose] def r4Poly : PolyZ :=
  [68091904, -152043520, -30703616, 165003264, 976740352, -3483791360, 4674425856, -3043361792,
   1879640576, -3289308160, 3868229888, -2079834048, 730318208, -782576832, 729045248, -269892416,
   -432147, 28430196, -18189554, 2531060, -1599379, 5957696, -20392584, -850898, 16879161,
   -3578326, -11486314, -568738, 5712457, -825902, -1966728, -104674, 729238, -93170, -175692,
   29282, 87846, 29282]

private def bs4 : List ℤ :=
  [1263929815330800251715507785196114608128, 44749510707754213614326271166751644123136,
   768914350877315043937179827166862221672448, 8541661384239190742392872460701004717506560,
   68952429575426852204662984793185082252533760, 431063828659698476131464322941086672476450816,
   2171961265152958964973598338544447241497521152, 9063720870800394967314653231200758504335138816,
   31947092436545218029157844599147510990998018560,
   96518936935286829261820517647908429436970703360,
   252790638548264211936969636242002590526961905408,
   579056062891957357194841136676879583074403361856,
   1168238219620947364945884435025644229694041522688,
   2087399038679913194548448536867131528101877094400,
   3317782876196975003952692595436223291433047110400,
   4706971452861422799287019717507834859188822249280,
   5975936323190362233857198660530307420085537948635,
   6802038619206816223476466314003289566735359013755,
   6949359669575236502026307513990269271114710948200,
   6376016089317414443669206866920396262042247458200,
   5253019073650561765108500358567786630708182837380,
   3883358353125685120322745439287045568455912364260,
   2572443016731646690678873682427155758515442731280,
   1523772960404066243202989097898940454634487584150,
   804801492586057093078918497811495588606699942525,
   377589534511675200746603831700936570311494532113,
   156610317316621170692253835871933684654292569356,
   57072899305116589259132166298661770012955908608,
   18133039343622269738078561428758968207205179110, 4973059561177113088691350609937376746620450310,
   1162231237825605634984222291436142561826938916, 227547783379078407191381089536092985611171152,
   36464797515827063718336602166222086563065716, 4627720383713027720240489415406123105398260,
   442554389517857113280721700589843188634560, 29386010636137385651727176272108521573248,
   1159379960231869192927407248885725403136, 18299933407424639799335052415202915328]

/-- Scaled raw quadratic entries for region 2 verification. -/
@[expose] def scaleRaw2 : List (ℕ × ℕ × PolyZ) :=
  rawGrpXq.map fun e ↦ (e.1, e.2.1, scaleZ (21 ^ 16 * 4 ^ (10 - e.2.2.length)) (substQuadZ e.2.2))

/-- Scaled raw quadratic entries for region 3 verification. -/
@[expose] def scaleRaw3 : List (ℕ × ℕ × PolyZ) :=
  rawGrpYp.map fun e ↦ (e.1, e.2.1, scaleZ (4 ^ (10 - e.2.2.length)) (substQuadZ e.2.2))

theorem deg_entries1 :
    entries1.all (fun e ↦ decide (e.1 ≤ 4) && decide (e.2.1 ≤ 4)) = true := by decide

theorem deg_entries2 :
    entries2.all (fun e ↦ decide (e.1 ≤ 4) && decide (e.2.1 ≤ 4)) = true := by decide

theorem deg_entries3 :
    entries3.all (fun e ↦ decide (e.1 ≤ 4) && decide (e.2.1 ≤ 4)) = true := by decide

theorem deg_entries4 :
    entries4.all (fun e ↦ decide (e.1 ≤ 4) && decide (e.2.1 ≤ 4)) = true := by decide

theorem collapse_entries1 : (collapseEntries entries1 == rawGrpXq) = true := by decide

theorem collapse_entries2 : (collapseEntries entries2 == scaleRaw2) = true := by decide

theorem collapse_entries3 : (collapseEntries entries3 == scaleRaw3) = true := by decide

theorem collapse_entries4 : (collapseEntries entries4 == rawGrpYp) = true := by decide

theorem r1_raw_drop16 :
    let r1Raw := polyEntriesHom (scaleZ 8 (mulZ [0, 1] [1, -1]))
      (scaleZ 2 (mulZ [1, 0, -1] [1, 1])) (mulZ [0, 1] [1, 1])
      (scaleZ 8 [0, 0, 0, 0, 0, 0, 0, 0, 1]) (scaleZ 11 [0, 0, 0, 0, 0, 0, 0, 0, 1]) [16]
      evalUatV4 entries1
    (r1Raw.take 16 == List.replicate 16 0) = true ∧ (trimZ (r1Raw.drop 16) == r1Poly) = true :=
  ⟨by decide, by decide⟩

theorem r2_raw_match :
    let r2Raw := polyEntriesHom (mulZ [6] (mulZ [1, -1] (mulZ [3, 1] (mulZ [1, 1] [5, 1]))))
      (mulZ [1, -1] (mulZ [7, 5] [13, 10, 1])) (mulZ (mulZ [1, 1] [5, 1]) [13, 10, 1])
      (scaleZ 9 (powZ [1, 2, 1] 2)) (scaleZ 13 (powZ [1, 2, 1] 2)) [256] id entries2
    (trimZ r2Raw == r2Poly) = true := by
  decide

theorem r3_raw_match :
    let r3Raw := polyEntriesHom (scaleZ 8 (mulZ [1, -1] [1, 1]))
      (mulZ [1, -1] (powZ [3, 1] 2)) (scaleZ 2 (mulZ [3, 1] [1, 1]))
      (scaleZ 9 (powZ [1, 2, 1] 2)) (scaleZ 13 (powZ [1, 2, 1] 2)) [256] id entries3
    (trimZ r3Raw == r3Poly) = true := by
  decide

theorem r4_raw_drop24 :
    let r4Raw := polyEntriesHom (scaleZ 8 (mulZ [0, 1] [1, -1]))
      (scaleZ 2 (mulZ [1, 0, -1] [1, 1])) (mulZ [0, 1] [1, 1])
      (scaleZ 8 [0, 0, 0, 0, 0, 0, 0, 0, 1]) (scaleZ 11 [0, 0, 0, 0, 0, 0, 0, 0, 1]) [16]
      evalUatV4 entries4
    (r4Raw.take 24 == List.replicate 24 0) = true ∧ (trimZ (r4Raw.drop 24) == r4Poly) = true :=
  ⟨by decide, by decide⟩

theorem signs_e1 :
    (List.zipWith (fun e chk ↦
      if chk then checkBernZ (if e.2.2.1 then e.2.2.2 else scaleZ (-1) e.2.2.2) 625 2401
      else if e.2.2.1 then e.2.2.2.all (0 ≤ ·) else e.2.2.2.all (· ≤ 0)) entries1 entries1Modes).all
      (· = true) = true ∧ entries1.length = entries1Modes.length :=
  ⟨by decide, by decide⟩

theorem signs_e2 :
    entries2.all (fun e ↦ checkBernZ (if e.2.2.1 then e.2.2.2 else scaleZ (-1) e.2.2.2) 3 7) =
      true := by
  decide

theorem signs_e3 :
    (List.zipWith (fun e chk ↦
      if chk then checkBernZ (if e.2.2.1 then e.2.2.2 else scaleZ (-1) e.2.2.2) 3 7
      else if e.2.2.1 then e.2.2.2.all (0 ≤ ·) else e.2.2.2.all (· ≤ 0)) entries3 entries3Modes).all
      (· = true) = true ∧ entries3.length = entries3Modes.length :=
  ⟨by decide, by decide⟩

theorem signs_e4 :
    entries4.all (fun e ↦ if e.2.2.1 then e.2.2.2.all (0 ≤ ·) else e.2.2.2.all (· ≤ 0)) =
      true := by
  decide

theorem r1Poly_nonneg {v : ℝ} (hv0 : 0 ≤ v) (hv57 : v ≤ 5 / 7) :
    0 ≤ evalZ r1Poly v := by
  refine nonneg_of_bernsteinSumZ_eq (p := r1Poly) (bs := bs1) (r := 5) (q := 7)
    (M := (35 : ℝ) ^ 45) (by positivity) (by decide) ?_ hv0 (by decide) (by norm_num; linarith)
  dsimp only [bs1, r1Poly]
  simp only [bernsteinSumZ_nil', bernsteinSumZ_cons', evalZ_nil, evalZ_cons, List.length]
  ring

theorem r2Poly_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz37 : z ≤ 3 / 7) :
    0 ≤ evalZ r2Poly z := by
  refine nonneg_of_bernsteinSumZ_eq (p := r2Poly) (bs := bs2) (r := 3) (q := 7)
    (M := (21 : ℝ) ^ 42) (by positivity) (by decide) ?_ hz0 (by decide) (by norm_num; linarith)
  dsimp only [bs2, r2Poly]
  simp only [bernsteinSumZ_nil', bernsteinSumZ_cons', evalZ_nil, evalZ_cons, List.length]
  ring

theorem r3Poly_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz37 : z ≤ 3 / 7) :
    0 ≤ evalZ r3Poly z := by
  refine nonneg_of_bernsteinSumZ_eq (p := r3Poly) (bs := bs3) (r := 3) (q := 7)
    (M := (21 : ℝ) ^ 34) (by positivity) (by decide) ?_ hz0 (by decide) (by norm_num; linarith)
  dsimp only [bs3, r3Poly]
  simp only [bernsteinSumZ_nil', bernsteinSumZ_cons', evalZ_nil, evalZ_cons, List.length]
  ring

theorem r4Poly_nonneg {v : ℝ} (hv0 : 0 ≤ v) (hv57 : v ≤ 5 / 7) :
    0 ≤ evalZ r4Poly v := by
  refine nonneg_of_bernsteinSumZ_eq (p := r4Poly) (bs := bs4) (r := 5) (q := 7)
    (M := (35 : ℝ) ^ 37) (by positivity) (by decide) ?_ hv0 (by decide) (by norm_num; linarith)
  dsimp only [bs4, r4Poly]
  simp only [bernsteinSumZ_nil', bernsteinSumZ_cons', evalZ_nil, evalZ_cons, List.length]
  ring

end NumDWCertificates

end Papers.arxiv_2411_03451
