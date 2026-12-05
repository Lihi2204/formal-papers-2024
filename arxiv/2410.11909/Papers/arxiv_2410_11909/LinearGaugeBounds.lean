module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Jung, "Stop using Landau gauge for
   Tight-binding Models", arXiv:2410.11909 (v1), https://arxiv.org/abs/2410.11909v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11909.CrystalModel
public import PaperLib.NumberTheory.IntegralLattice.RationalMatrixLattice.CoprimeErasure
public import PaperLib.NumberTheory.IntegralLattice.RationalMatrixLattice.MatrixGcd
public import PaperLib.NumberTheory.IntegralLattice.RationalMatrixLattice.PreimageSublattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # Linear Vector Potential Bounds, Preimage Sublattices, and Textbook Crystals
Formalizes Section 3 (`main.tex:102–188`), Appendix A Notations 4–8 (`main.tex:335–402`), and
Appendix B (Lemmas 8.2–8.4, Theorem 8.5, Lemmas 8.6–8.8, Theorem 8.9; `main.tex:628–1117`) of
`arXiv:2410.11909v1` (`bilinear_gcd_dvd_mul`, `linear_congruence_sublattice`,
`rat_preimage_sublattice`, `linear_gauge_main_lower_bound`, `linear_gauge_optimal_spec`,
`paramLinear_optimal_and_lower_bound`, `landau_gauge_spec`, and Table 1 crystals `squareCrystal`,
`triangularCrystal`, `honeycombCrystal`, `kagomeCrystal`). -/
public section
noncomputable section
namespace Papers.arxiv_2410_11909
open Matrix PaperLib PaperLib.Matrix Submodule

/-- Explicit `2 × 2` matrix `[[a, b], [c, d]]` over `R`. -/
def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
@[simp] lemma mat2_zero_zero {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := by simp [mat2]
@[simp] lemma mat2_zero_one {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := by simp [mat2]
@[simp] lemma mat2_one_zero {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := by simp [mat2]
@[simp] lemma mat2_one_one {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := by simp [mat2]
@[simp] lemma det_mat2 {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by rw [Matrix.det_fin_two]; simp
@[simp] lemma transpose_mat2 {R : Type*} (a b c d : R) :
    (mat2 a b c d)ᵀ = mat2 a c b d := by ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma map_mat2 {R S : Type*} (f : R → S) (a b c d : R) :
    (mat2 a b c d).map f = mat2 (f a) (f b) (f c) (f d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma mat2_mul {R : Type*} [CommRing R] (a b c d e f g h : R) :
    mat2 a b c d * mat2 e f g h = mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g)
      (c * f + d * h) := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
private lemma int_map_mul (X Y : Matrix (Fin 2) (Fin 2) ℤ) : (X * Y).map (Int.cast : ℤ → ℚ) =
    X.map Int.cast * Y.map Int.cast := by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma rat_den_eq_one_iff (q : ℚ) : q.den = 1 ↔ ∃ z : ℤ, q = z :=
  ⟨fun h ↦ ⟨q.num, by rw [← q.num_div_den, h]; simp⟩, (·.elim fun z h ↦ h ▸ Rat.den_intCast z)⟩
private lemma rat_den_dvd_of_mul_int {r : ℚ} {m z : ℤ} (h : r * m = z) : (r.den : ℤ) ∣ m := by
  rw [← r.num_div_den, div_mul_eq_mul_div, div_eq_iff (Nat.cast_ne_zero.mpr r.den_nz)] at h
  exact Int.natCast_dvd.mpr (r.reduced.symm.dvd_of_dvd_mul_left ⟨z.natAbs, by
    rw [← Int.natAbs_mul, show r.num * m = z * r.den by exact_mod_cast h, Int.natAbs_mul,
      Int.natAbs_natCast, mul_comm]⟩)
private lemma rat_mul_int_den_eq_one_iff (r : ℚ) (m : ℤ) : (r * m).den = 1 ↔ (r.den : ℤ) ∣ m :=
  (rat_den_eq_one_iff _).trans ⟨fun ⟨_, hz⟩ ↦ rat_den_dvd_of_mul_int hz, fun ⟨k, hk⟩ ↦
    ⟨r.num * k, by rw [hk]; push_cast; linear_combination (k : ℚ) * r.mul_den_eq_num⟩⟩
private lemma int_gcd_pos {x y : ℤ} (hxy : ¬ (x = 0 ∧ y = 0)) : 0 < Int.gcd x y :=
  Nat.pos_of_ne_zero fun h ↦ hxy ⟨Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).1,
    Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).2⟩
private lemma div_eq_of_mul {a b c : ℤ} (hb : b ≠ 0) (h : a = b * c) : a / b = c :=
  h ▸ Int.mul_ediv_cancel_left c hb
private lemma int_gcd_ediv_eq_one {x y : ℤ} (hxy : ¬ (x = 0 ∧ y = 0)) :
    Int.gcd (x / (Int.gcd x y : ℤ)) (y / (Int.gcd x y : ℤ)) = 1 := by
  have hg := int_gcd_pos hxy; have hne : (Int.gcd x y : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
  obtain ⟨x', hx'⟩ := Int.gcd_dvd_left x y; obtain ⟨y', hy'⟩ := Int.gcd_dvd_right x y
  rw [div_eq_of_mul hne hx', div_eq_of_mul hne hy']; exact Nat.mul_left_cancel hg (by
    change Int.gcd x y * Nat.gcd x'.natAbs y'.natAbs = Int.gcd x y * 1
    rw [← Nat.gcd_mul_left, ← Int.natAbs_natCast (Int.gcd x y), ← Int.natAbs_mul, ← hx',
      ← Int.natAbs_mul, ← hy', mul_one]; rfl)
private lemma rat_div_nat_den_of_not_dvd {Φ : ℚ} {m : ℕ} (hm : m.Prime)
    (hndvd : ¬ (m : ℤ) ∣ Φ.num) : (Φ / (m : ℚ)).den = m * Φ.den := by
  have hq : Φ / m * ((m * Φ.den : ℕ) : ℚ) = Φ.num := by rw [Nat.cast_mul, ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne_zero), Φ.mul_den_eq_num]
  have hz : Φ.num * ((Φ / m).den : ℤ) = ((m * Φ.den : ℕ) : ℤ) * (Φ / m).num :=
    Int.cast_injective (α := ℚ) (by
      simp only [Int.cast_mul, Int.cast_natCast]; rw [← hq, ← (Φ / m).mul_den_eq_num]; ring)
  exact Nat.dvd_antisymm (Int.natCast_dvd.mp (rat_den_dvd_of_mul_int (m := (m * Φ.den : ℕ)) hq))
    (((hm.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hndvd)).mul_left
      Φ.reduced.symm).dvd_of_dvd_mul_left ⟨(Φ / m).num.natAbs, by
        simpa [Int.natAbs_mul] using congr_arg Int.natAbs hz⟩)
private lemma det_eq_ratGcd_sq_mul_primPart (Q : Matrix (Fin 2) (Fin 2) ℚ) : Q.det =
    Q.ratGcd ^ 2 * (Q.primPart.det : ℚ) := by
  conv_lhs => rw [← Matrix.ratGcd_smul_primPart Q, det_smul, Fintype.card_fin]
  exact congr_arg (Q.ratGcd ^ 2 * ·) ((Int.castRingHom ℚ).map_det Q.primPart).symm

/-! ### Section 1: Appendix A (`main.tex:335–401`) & Appendix B (Lemmas 8.2–8.8, `628–963`) -/
/-- Appendix A Notation 6 (`main.tex:360–374`): general Bézout solution characterization. -/
theorem bezout_general_solution_iff {a b x y : ℤ} (hab : ¬ (a = 0 ∧ b = 0)) :
    a * x + b * y = Int.gcd a b ↔ ∃ n : ℤ, x = Int.gcdA a b + n * (b / Int.gcd a b) ∧
      y = Int.gcdB a b - n * (a / Int.gcd a b) := by
  let g : ℤ := Int.gcd a b; have hg : 0 < g := Int.natCast_pos.mpr (int_gcd_pos hab)
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b; obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
  have ha'e : a / g = a' := ha' ▸ Int.mul_ediv_cancel_left a' hg.ne'
  have hb'e : b / g = b' := hb' ▸ Int.mul_ediv_cancel_left b' hg.ne'
  have hcop : Int.gcd a' b' = 1 := ha'e ▸ hb'e ▸ int_gcd_ediv_eq_one hab
  have hbez := Int.gcd_eq_gcd_ab a b; refine ⟨fun hxy ↦ ?_, fun ⟨n, hx, hy⟩ ↦ by
    rw [hx, hy, ha'e, hb'e]; linear_combination -hbez + n * b' * ha' - n * a' * hb'⟩
  have hrel : a' * (x - Int.gcdA a b) + b' * (y - Int.gcdB a b) = 0 := (mul_eq_zero.mp (by
    linear_combination (x - Int.gcdA a b) * ha'.symm + (y - Int.gcdB a b) * hb'.symm + hxy +
      hbez : g * _ = 0)).resolve_left hg.ne'
  rw [ha'e, hb'e]; rcases eq_or_ne b' 0 with rfl | hb'0
  · rw [Int.gcd_zero_right] at hcop; rcases Int.natAbs_eq_iff.mp hcop with rfl | rfl <;>
      [exact ⟨Int.gcdB a b - y, by omega, by omega⟩; exact ⟨y - Int.gcdB a b, by omega, by omega⟩]
  · obtain ⟨n, hn⟩ : b' ∣ x - Int.gcdA a b := Int.natAbs_dvd_natAbs.mp
      ((Nat.Coprime.symm hcop).dvd_of_dvd_mul_left (Int.natAbs_mul a' _ ▸
        Int.natAbs_dvd_natAbs.mpr ⟨-(y - Int.gcdB a b), by linear_combination hrel⟩))
    exact ⟨n, by linarith, by linarith [(mul_eq_zero.mp (show b' * (y - (Int.gcdB a b - n * a'))
      = 0 by linear_combination hrel - a' * hn)).resolve_left hb'0]⟩
/-- Appendix A Notations 4 & 7 (`main.tex:335–343, 378–393`): rational matrix `gcd`/primPart. -/
theorem ratMatrix_gcd_decomp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) : (0 : ℚ).den = 1 ∧
    (0 : ℚ).num = 0 ∧ M = ((M.ratGcd.num : ℚ) / M.ratGcd.den) • M.primPart.map (Int.cast : ℤ → ℚ)
    ∧ Nat.Coprime M.ratGcd.num.natAbs M.ratGcd.den ∧ (M ≠ 0 → M.primPart.intGcd = 1) :=
  ⟨rfl, rfl, by rw [Rat.num_div_den, Matrix.ratGcd_smul_primPart], M.ratGcd.reduced,
    Matrix.intGcd_primPart⟩
/-- Appendix A Notation 8 (`main.tex:396–401`): `Int.coprimePart` maximality & `77` witness. -/
theorem isGreatest_coprimePart {a b : ℤ} (hb : b ≠ 0) : IsGreatest {n : ℕ | (n : ℤ) ∣ b ∧
    Int.gcd (n : ℤ) a = 1} (Int.coprimePart a b) ∧ Int.coprimePart 120 (-1386) = 77 := by
  have hne : (-1386 : ℤ) ≠ 0 := by decide
  have hcop : Nat.Coprime (Int.coprimePart 120 (-1386)) 120 := by
    simpa using Int.coprime_coprimePart (a := 120) hne
  refine ⟨⟨⟨Int.coprimePart_dvd hb, by simpa [Int.gcd] using Int.coprime_coprimePart hb⟩,
    fun _ ⟨hnb, hna⟩ ↦ Nat.le_of_dvd (Int.coprimePart_pos hb) (Int.coprimePart_def a b ▸
      Nat.dvd_coprimePart (Int.natAbs_ne_zero.mpr hb) (Int.natCast_dvd.mp hnb) (by
        simpa [Int.gcd] using hna))⟩, Nat.dvd_antisymm
    (((hcop.pow_right 2).coprime_dvd_right (by norm_num : 18 ∣ 120 ^ 2)).dvd_of_dvd_mul_left
      (by simpa using Int.natCast_dvd.mp (Int.coprimePart_dvd hne)))
    (Int.coprimePart_def 120 (-1386) ▸ Nat.dvd_coprimePart (by decide) (by decide) (by decide))⟩
/-- Appendix B Lemma 8.2 (`lemma:MMT`, `main.tex:628–630`): `M J Mᵀ = |M| • J` & skew scaling. -/
theorem symplectic_conj_mat2 {R : Type*} [CommRing R] (M A : Matrix (Fin 2) (Fin 2) R) :
    M * mat2 0 (-1) 1 0 * Mᵀ = M.det • mat2 0 (-1) 1 0 ∧
      (M * A * Mᵀ) 1 0 - (M * A * Mᵀ) 0 1 = M.det * (A 1 0 - A 0 1) :=
  ⟨(show mat2 (0 : R) (-1) 1 0 = Matrix.stdSkewTwo R by ext i j; fin_cases i <;> fin_cases j <;>
    simp).symm ▸ Matrix.mul_stdSkewTwo_mul_transpose M, by simp only [Matrix.mul_apply,
    transpose_apply, Fin.sum_univ_two, Matrix.det_fin_two]; ring⟩
/-- Appendix B Lemma 8.3 (`lemma:cx+dy`, `main.tex:642–650`): universal Bézout product and
determinant coprimality over all integer Bézout pairs `(x, y)` and `(u, v)`. -/
theorem bezout_det_coprime {a b c d : ℤ} (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    {x y u v : ℤ} (hxy : a * x + b * y = Int.gcd a b) (huv : c * u + d * v = Int.gcd c d) :
    mat2 a b c d * mat2 x u y v = mat2 1 (a * u + b * v) (c * x + d * y) 1 ∧
      Int.gcd (a * d - b * c) (c * x + d * y) = 1 := by
  have hxy' : a * x + b * y = 1 := by simpa [hab] using hxy
  have huv' : c * u + d * v = 1 := by simpa [hcd] using huv
  exact ⟨by rw [mat2_mul, hxy', huv'], Int.gcd_det_mul_add_eq_one hcd hxy'⟩
/-- Appendix A Notation 6 (`main.tex:369–371`) & Appendix B Lemma 8.3 (`lemma:cx+dy`):
shifted-Bézout parameterization of `bezout_det_coprime`. -/
theorem bezout_det_coprime_shift {a b c d : ℤ} (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1)
    (n m : ℤ) :
    let x := Int.gcdA a b + n * b
    let y := Int.gcdB a b - n * a
    let u := Int.gcdA c d + m * d
    let v := Int.gcdB c d - m * c
    mat2 a b c d * mat2 x u y v = mat2 1 (a * u + b * v) (c * x + d * y) 1 ∧
      Int.gcd (a * d - b * c) (c * x + d * y) = 1 := by
  intro x y u v
  have hab_ne : ¬ (a = 0 ∧ b = 0) := fun ⟨ha, hb⟩ ↦ by simp [ha, hb] at hab
  have hcd_ne : ¬ (c = 0 ∧ d = 0) := fun ⟨hc, hd⟩ ↦ by simp [hc, hd] at hcd
  have hxy : a * x + b * y = Int.gcd a b := by
    rw [bezout_general_solution_iff hab_ne]; exact ⟨n, by simp [x, y, hab]⟩
  have huv : c * u + d * v = Int.gcd c d := by
    rw [bezout_general_solution_iff hcd_ne]; exact ⟨m, by simp [u, v, hcd]⟩
  exact bezout_det_coprime hab hcd hxy huv
/-- Canonical `(Int.gcdA, Int.gcdB)` specialization of Appendix B Lemma 8.3 (`lemma:cx+dy`). -/
theorem bezout_det_coprime_gcdAB {a b c d : ℤ} (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1) :
    mat2 a b c d * mat2 (Int.gcdA a b) (Int.gcdA c d) (Int.gcdB a b) (Int.gcdB c d) =
        mat2 1 (a * Int.gcdA c d + b * Int.gcdB c d) (c * Int.gcdA a b + d * Int.gcdB a b) 1 ∧
      Int.gcd (a * d - b * c) (c * Int.gcdA a b + d * Int.gcdB a b) = 1 := by
  simpa using bezout_det_coprime_shift hab hcd 0 0
/-- Appendix B Lemma 8.4 (`eq:ax+by=cZ`, `main.tex:662–687`;
`Papers/arxiv_2410_11909/README.md` (`## Formalization Notes`, Item 4)). -/
theorem linear_congruence_sublattice (a b c : ℤ) :
    Set.range (fun u : Fin 2 → ℤ ↦ Matrix.linearCongruenceBasis a b c *ᵥ u) =
        {v : Fin 2 → ℤ | ∃ k : ℤ, a * v 0 + b * v 1 = c * k} ∧
      (a = 0 ∧ b = 0 → Matrix.linearCongruenceBasis a b c = 1) ∧
      (¬ (a = 0 ∧ b = 0) → (Matrix.linearCongruenceBasis a b c).map (Int.cast : ℤ → ℚ) =
          mat2 (Int.gcdA a b : ℚ) (-b) (Int.gcdB a b) a *
            mat2 ((c : ℚ) / Int.gcd (Int.gcd a b) c) 0 0 (1 / (Int.gcd a b : ℚ)) ∧
        (Matrix.linearCongruenceBasis a b c).det = c / Int.gcd (Int.gcd a b) c) ∧
      (b ≠ 0 → (Matrix.linearCongruenceBasis a b c).map (Int.cast : ℤ → ℚ) =
        mat2 0 (-b : ℚ) 1 a * mat2 (Int.gcd a b : ℚ) 0 (-Int.gcdA a b) 1 *
          mat2 ((c : ℚ) / (b * Int.gcd (Int.gcd a b) c)) 0 0 (1 / (Int.gcd a b : ℚ))) ∧
      (0 < c → ∀ T : Matrix (Fin 2) (Fin 2) ℤ, (Set.range (fun u : Fin 2 → ℤ ↦ T *ᵥ u) =
          {v : Fin 2 → ℤ | ∃ k : ℤ, a * v 0 + b * v 1 = c * k} ∧ 0 < T.det) ↔ ∃ M :
          Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 ∧ T = Matrix.linearCongruenceBasis a b c * M) := by
  refine ⟨Matrix.range_mulVec_linearCongruenceBasis a b c, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸
    Matrix.linearCongruenceBasis_zero c, fun hab ↦ ⟨?_, by
      rw [Matrix.det_linearCongruenceBasis]; simp only [hab, ↓reduceIte]⟩, fun hb ↦ ?_,
    fun hc T ↦ (Matrix.range_mulVec_linearCongruenceBasis a b c) ▸
      Matrix.range_mulVec_eq_and_det_pos_iff _ T (by
        rw [Matrix.det_linearCongruenceBasis]; split_ifs with hab; · simp
        exact Int.ediv_pos_of_pos_of_dvd hc (Int.natCast_pos.mpr
          (int_gcd_pos fun h ↦ hc.ne' h.2)).le (Int.gcd_dvd_right _ _))⟩
  · have hg₁ : 0 < (Int.gcd a b : ℤ) := Int.natCast_pos.mpr (int_gcd_pos hab)
    have hd : ∀ {x g : ℤ}, 0 < g → g ∣ x → ((x / g : ℤ) : ℚ) = x / g := fun hg ⟨k, hk⟩ ↦ by
      rw [hk, Int.mul_ediv_cancel_left k hg.ne']; push_cast; field_simp
    rw [Matrix.linearCongruenceBasis_def]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [hab, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.map_apply,
        of_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.reduceEq, mat2_zero_zero,
        mat2_zero_one, mat2_one_zero, mat2_one_one, Int.cast_mul, Int.cast_neg] <;>
      (try rw [hd (Int.natCast_pos.mpr (int_gcd_pos fun h ↦ hg₁.ne' h.1))
        (Int.gcd_dvd_right _ c)]) <;> (try rw [hd hg₁ (Int.gcd_dvd_right a b)]) <;>
      (try rw [hd hg₁ (Int.gcd_dvd_left a b)]) <;> (push_cast; ring)
  · rw [Matrix.linearCongruenceBasis_eq_of_ne_zero a b c hb]; congr 1 <;> [congr 1; skip] <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal])
/-- Sublattice divisibility corollary of Appendix B Theorem 8.5 (`theorem:|T|=q^2/(q,ad-bc)`). -/
theorem det_ratPreimageBasis_dvd_of_mul_int (Q : Matrix (Fin 2) (Fin 2) ℚ)
    (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hQT : ∀ i j : Fin 2, ((Q * T.map (Int.cast : ℤ → ℚ)) i j).den = 1) :
    ((Q.ratGcd.den ^ 2 : ℤ) / Int.gcd (Q.ratGcd.den : ℤ) Q.primPart.det) ∣ T.det := by
  choose u hu using fun j : Fin 2 ↦ (by
    rw [← Set.mem_range, Matrix.range_mulVec_ratPreimageBasis Q]; intro i
    exact (rat_den_eq_one_iff _).mp (hQT i j) |>.imp fun z hz ↦ by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hz :
    ∃ u : Fin 2 → ℤ, Matrix.ratPreimageBasis Q *ᵥ u = fun i ↦ T i j)
  rw [show T = Matrix.ratPreimageBasis Q * Matrix.of fun i j ↦ u j i by ext i j; simpa
    [Matrix.mul_apply, Matrix.mulVec, dotProduct] using (congr_fun (hu j) i).symm, Matrix.det_mul,
    Matrix.det_ratPreimageBasis Q]; exact dvd_mul_right _ _
/-- Appendix B Theorem 8.5 (`theorem:|T|=q^2/(q,ad-bc)`, `main.tex:725–755`;
`Papers/arxiv_2410_11909/README.md` (`## Formalization Notes`, Item 4)). -/
theorem rat_preimage_sublattice (Q : Matrix (Fin 2) (Fin 2) ℚ) :
    Set.range (fun u : Fin 2 → ℤ ↦ Matrix.ratPreimageBasis Q *ᵥ u) =
        {v : Fin 2 → ℤ | ∀ i : Fin 2, ((Q *ᵥ (Int.cast ∘ v)) i).den = 1} ∧
      (Matrix.ratPreimageBasis Q).det = (Q.ratGcd.den ^ 2 : ℤ) / Int.gcd Q.ratGcd.den
        Q.primPart.det ∧ (Q = 0 → Matrix.ratPreimageBasis Q = 1) ∧
      (Q ≠ 0 → Q.det = 0 → let w := Matrix.rankOneRowPrimitive Q.primPart
        Matrix.ratPreimageBasis Q = mat2 (Int.gcdA w.1 w.2) (-w.2) (Int.gcdB w.1 w.2) w.1 *
          mat2 (Q.ratGcd.den : ℤ) 0 0 1 ∧ (Matrix.ratPreimageBasis Q).det = (Q.ratGcd.den : ℤ)) ∧
      (∀ T : Matrix (Fin 2) (Fin 2) ℤ, 0 < T.det → Set.range (fun u : Fin 2 → ℤ ↦ T *ᵥ u) =
          {v : Fin 2 → ℤ | ∀ i : Fin 2, ((Q *ᵥ (Int.cast ∘ v)) i).den = 1} →
        T.det = (Q.ratGcd.den ^ 2 : ℤ) / Int.gcd (Q.ratGcd.den : ℤ) Q.primPart.det ∧
          ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 ∧ T = Matrix.ratPreimageBasis Q * M) := by
  have hset : {v : Fin 2 → ℤ | ∀ i : Fin 2, ((Q *ᵥ (Int.cast ∘ v)) i).den = 1} =
      {v : Fin 2 → ℤ | ∀ i : Fin 2, ∃ z : ℤ, (Q *ᵥ (Int.cast ∘ v)) i = z} := by
    ext v; simp only [Set.mem_ofPred, rat_den_eq_one_iff]
  refine ⟨hset ▸ Matrix.range_mulVec_ratPreimageBasis Q, Matrix.det_ratPreimageBasis Q,
    fun h ↦ h ▸ Matrix.ratPreimageBasis_zero, fun hQ hQdet ↦ ?_,
    fun T hT_pos hr ↦ Matrix.det_eq_of_range_mulVec_ratPreimage Q hT_pos (hset ▸ hr)⟩
  have hQt : Q.primPart.det = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp
    ((det_eq_ratGcd_sq_mul_primPart Q).symm.trans hQdet)).resolve_left
    (pow_ne_zero 2 ((Matrix.ratGcd_pos_iff Q).mpr hQ).ne'))
  have hq : (0 : ℤ) < Q.ratGcd.den := Int.natCast_pos.mpr Q.ratGcd.pos
  refine ⟨by rw [Matrix.ratPreimageBasis_def]; simp only [hQ, hQt, ↓reduceIte]; congr 1 <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]), by
    rw [Matrix.det_ratPreimageBasis Q, hQt, Int.gcd_zero_right, Int.natAbs_of_nonneg hq.le, sq,
      Int.mul_ediv_cancel_left _ hq.ne']⟩
/-- Appendix B Lemma 8.6 (`lemma:(a,cx-b)` (1), `main.tex:877–883`;
`Papers/arxiv_2410_11909/README.md` (`## Formalization Notes`, Item 5)). -/
theorem linear_progression_mod_image {a b c : ℤ} (ha : 0 < a) (hac : Int.gcd a c = 1) :
    Finset.image (fun k : Fin a.toNat ↦ ((c * (k : ℤ) - b) % a).toNat) Finset.univ =
      Finset.range a.toNat := by
  refine Finset.eq_of_subset_of_card_le (fun _ hr ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp hr
    hk ▸ Finset.mem_range.mpr (by have := Int.emod_lt_of_pos (c * (k : ℤ) - b) ha; omega)) ?_
  rw [Finset.card_range, Finset.card_image_of_injective _ fun k l hkl ↦ Fin.ext
    (Nat.cast_injective (Int.modEq_sub_mul_of_coprime hac (Nat.cast_nonneg k.1)
      (by have := k.isLt; omega) (Nat.cast_nonneg l.1) (by have := l.isLt; omega)
      (show (c * (k : ℤ) - b) % a = (c * (l : ℤ) - b) % a by
        simpa [Int.toNat_of_nonneg (Int.emod_nonneg _ ha.ne')] using congr_arg Int.ofNat hkl))),
    Finset.card_fin]
/-- Appendix B Lemma 8.6 (`lemma:(a,cx-b)` (2), `main.tex:887–890`;
`Papers/arxiv_2410_11909/README.md` (`## Formalization Notes`, Item 5)). -/
theorem exists_coprime_linear_progression {a b c : ℤ} (ha : a ≠ 0) (hbc : Int.gcd b c = 1) :
    (∀ x : ℤ, Int.gcd a (c * x - b) = 1 ↔ Int.gcd (Int.coprimePart c a : ℤ) (c * x - b) = 1) ∧
      Int.gcd a (c * (1 + b * Int.gcdA c (Int.coprimePart c a)) - b) = 1 :=
  ⟨fun _ ↦ Int.gcd_sub_eq_one_iff_coprimePart ha hbc,
    Int.gcd_mul_one_add_mul_gcdA_sub_eq_one ha hbc⟩
/-- Appendix B Lemma 8.7 (`lemma:(ax,by)=(ax,y)(x,by)/(x,y)`, `main.tex:927–932`). -/
theorem gcd_mul_coprime_div {a b x y : ℤ} (hab : Int.gcd a b = 1) (hxy : x ≠ 0 ∨ y ≠ 0) :
    Int.gcd x y ∣ Int.gcd (a * x) y * Int.gcd x (b * y) ∧
      Int.gcd (a * x) (b * y) = (Int.gcd (a * x) y * Int.gcd x (b * y)) / Int.gcd x y :=
  let h := Int.gcd_mul_left_mul_right (x := x) (y := y) hab; ⟨⟨_, by rw [← h, mul_comm]⟩, by
    rw [← h, Nat.mul_div_cancel _ (int_gcd_pos fun ⟨hx, hy⟩ ↦ hxy.elim (· hx) (· hy))]⟩
/-- Appendix B Lemma 8.8 (`lemma:(a,b,c)=(x,y)=1=>(ax+by,cy)|ac` (1), `main.tex:945–951`). -/
theorem bilinear_gcd_dvd_mul {a b c x y : ℤ} (hxy : Int.gcd x y = 1) :
    (Int.gcd (a * x + b * y) (c * y) : ℤ) ∣ a * c :=
  Int.natCast_dvd.mpr (Int.gcd_add_mul_dvd_mul hxy)
/-- Appendix B Lemma 8.8 (2) (`main.tex:955–963`;
`Papers/arxiv_2410_11909/README.md` (`## Formalization Notes`, Item 6)):
`(a x + b y, c y) = a c`. -/
theorem bilinear_gcd_eq_mul {a b c k : ℤ} (ha : 0 < a) (hc : 0 < c)
    (habc : Nat.Coprime (Int.gcd a b) c.natAbs) (hk : k ≠ 0) (hkc : Int.gcd k c = 1) :
    let g : ℤ := Int.gcd b c; let c' : ℤ := c / g; let y : ℤ := a * k
    let x : ℤ := c + ((b * c * k) / g) * Int.gcdA c' (Int.coprimePart c' (a * k)) - b * k
    Int.gcd x y = 1 ∧ (Int.gcd (a * x + b * y) (c * y) : ℤ) = a * c := by
  intro g c' y x; have hg : 0 < g := Int.natCast_pos.mpr (int_gcd_pos fun h ↦ hc.ne' h.2)
  obtain ⟨b0, hb0⟩ := Int.gcd_dvd_left b c
  obtain ⟨hcop, hmax⟩ := Int.gcd_add_mul_eq_mul ha hc habc hk hkc
  rw [show x = c * (1 + (b / g) * k * Int.gcdA c' (Int.coprimePart c' (a * k))) - b * k by
    dsimp only [x]; rw [div_eq_of_mul hg.ne' hb0, show b * c * k = g * (c * (b0 * k)) by
      rw [hb0]; ring, Int.mul_ediv_cancel_left _ hg.ne']; ring]
  exact ⟨hcop, hmax ▸ Int.natAbs_of_nonneg (mul_pos ha hc).le⟩

/-! ### Section 2: Appendix B Theorem 8.9 for Linear Vector Potentials (`main.tex:1002–1117`) -/
/-- Key intermediate divisibility (`main.tex:1037–1080`): `(D̃ᵀ Ã).intGcd ∣ |det D̃|`. -/
theorem intGcd_primPart_transpose_mul_dvd_det {D A : Matrix (Fin 2) (Fin 2) ℚ} (hD01 : D 0 1 = 0)
    (hA : A ≠ 0) : (D.primPartᵀ * A.primPart).intGcd ∣ D.primPart.det.natAbs := by
  let Dt := D.primPart; let At := A.primPart; let M := Dtᵀ * At
  have hDt01 : Dt 0 1 = 0 := by dsimp only [Dt]; rw [Matrix.primPart_def, map_apply,
    clearDen_def, of_apply, hD01]; simp
  have hDt_det : Dt.det.natAbs = (Dt 0 0 * Dt 1 1).natAbs := by simp [det_fin_two, hDt01]
  have hcol : ∀ j : Fin 2, M.intGcd ∣ Int.gcd (At 0 j) (At 1 j) * Dt.det.natAbs := fun j ↦
    dvd_trans (Nat.dvd_gcd (Int.natCast_dvd.mp (Matrix.intGcd_dvd 0 j))
      (Int.natCast_dvd.mp (Matrix.intGcd_dvd 1 j))) (by
    rcases eq_or_ne (Int.gcd (At 0 j) (At 1 j)) 0 with hcj | hcj
    · obtain ⟨h0, h1⟩ := Nat.gcd_eq_zero_iff.mp hcj; simp [M, Matrix.mul_apply, Fin.sum_univ_two,
        Int.natAbs_eq_zero.mp h0, Int.natAbs_eq_zero.mp h1]
    · let cj := Int.gcd (At 0 j) (At 1 j)
      obtain ⟨x, hx⟩ := Int.gcd_dvd_left (At 0 j) (At 1 j)
      obtain ⟨y, hy⟩ := Int.gcd_dvd_right (At 0 j) (At 1 j)
      have hxy := int_gcd_ediv_eq_one (x := At 0 j) (y := At 1 j) fun h ↦ hcj (by simp [h.1, h.2])
      rw [div_eq_of_mul (Int.natCast_ne_zero.mpr hcj) hx,
        div_eq_of_mul (Int.natCast_ne_zero.mpr hcj) hy] at hxy
      change Nat.gcd (M 0 j).natAbs (M 1 j).natAbs ∣ cj * Dt.det.natAbs
      rw [show M 0 j = (cj : ℤ) * (Dt 0 0 * x + Dt 1 0 * y) by
          simp only [M, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two]
          linear_combination Dt 0 0 * hx + Dt 1 0 * hy,
        show M 1 j = (cj : ℤ) * (Dt 1 1 * y) by
          simp only [M, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, hDt01]
          linear_combination Dt 1 1 * hy, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
        hDt_det]
      exact Nat.gcd_mul_left cj _ _ ▸ mul_dvd_mul_left cj (Int.gcd_add_mul_dvd_mul hxy))
  let c0 := Int.gcd (At 0 0) (At 1 0); let c1 := Int.gcd (At 0 1) (At 1 1)
  have hAt : Nat.gcd c0 c1 ∣ At.intGcd := Matrix.intGcd_def At ▸ Finset.dvd_gcd fun ⟨i, j⟩ _ ↦ by
    fin_cases i <;> fin_cases j <;> simp only [c0, c1]
    exacts [(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _), (Nat.gcd_dvd_right _ _).trans
      (Nat.gcd_dvd_left _ _), (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _),
      (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)]
  rw [Matrix.intGcd_primPart hA] at hAt; exact dvd_trans (Nat.dvd_gcd (hcol 0) (hcol 1))
    (by rw [Nat.gcd_mul_right c0 Dt.det.natAbs c1, Nat.dvd_one.mp hAt, one_mul])
/-- Appendix B Theorem 8.9 (1) (`main.tex:1012, 1031–1090`): linear-gauge denominator dvd. -/
theorem linear_gauge_den_dvd_det {D A : Matrix (Fin 2) (Fin 2) ℚ} {T : Matrix (Fin 2) (Fin 2) ℤ}
    {Φ : ℚ} (hD01 : D 0 1 = 0) (hΦ : A 1 0 - A 0 1 = Φ)
    (hDAT : ∀ i j : Fin 2, ((Dᵀ * A * T.map (Int.cast : ℤ → ℚ)) i j).den = 1) :
    ((Φ * (D.primPart.det : ℚ) * D.ratGcd).den : ℤ) ∣ T.det := by
  by_cases hD : D = 0; · subst hD; simp
  by_cases hA : A = 0; · subst hA; subst hΦ; simp
  by_cases hDt_det : D.primPart.det = 0; · rw [hDt_det]; simp
  let Q := Dᵀ * A; let M : Matrix (Fin 2) (Fin 2) ℤ := D.primPartᵀ * A.primPart
  have hM_ne : M ≠ 0 := fun hM0 ↦ Matrix.primPart_ne_zero hA (Matrix.ext fun i j ↦ by
    have h0 := congr_arg (D.primPartᵀ.adjugate * ·) hM0
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, det_transpose, Matrix.mul_zero] at h0
    have hij := congr_arg (· i j) h0; simp only [Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
    exact (mul_eq_zero.mp hij).resolve_left hDt_det)
  let g := M.intGcd; have hg : 0 < g := Nat.pos_of_ne_zero (mt Matrix.intGcd_eq_zero_iff.mp hM_ne)
  let M' : Matrix (Fin 2) (Fin 2) ℤ := M.map (· / (g : ℤ))
  have hMM' : M = (g : ℤ) • M' := Matrix.ext fun i j ↦ by
    obtain ⟨k, hk⟩ := Matrix.intGcd_dvd (M := M) i j
    simpa [M', hk, show (M.intGcd : ℤ) = g from rfl] using congr_arg ((g : ℤ) * ·)
      (Int.mul_ediv_cancel_left k (Int.natCast_ne_zero.mpr hg.ne')).symm
  have hM'_gcd : M'.intGcd = 1 := Nat.mul_left_cancel hg (by
    rw [mul_one, Matrix.intGcd_def M', show g * Finset.univ.gcd (fun p : Fin 2 × Fin 2 ↦
      (M' p.1 p.2).natAbs) = Finset.univ.gcd fun p : Fin 2 × Fin 2 ↦ g * (M' p.1 p.2).natAbs by
      simp [Finset.gcd_mul_left], Finset.gcd_congr rfl fun p _ ↦ by
      rw [← Int.natAbs_natCast g, ← Int.natAbs_mul, ← show M p.1 p.2 = (g : ℤ) * M' p.1 p.2 from
        congr_arg (· p.1 p.2) hMM'], ← Matrix.intGcd_def M])
  have hQ_ratGcd : Q.ratGcd = D.ratGcd * A.ratGcd * (g : ℚ) := (show Q = (D.ratGcd * A.ratGcd *
      (g : ℚ)) • M'.map (Int.cast : ℤ → ℚ) by
      dsimp only [Q]; conv_lhs => rw [← D.ratGcd_smul_primPart, ← A.ratGcd_smul_primPart]
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← transpose_map, ← int_map_mul]
      ext i j; have hij := congr_arg (Int.cast : ℤ → ℚ) (congr_arg (· i j) hMM')
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Int.cast_mul,
        Int.cast_natCast] at hij ⊢; linear_combination D.ratGcd * A.ratGcd * hij) ▸
    Matrix.ratGcd_smul_prim_intMatrix hM'_gcd (mul_pos (mul_pos ((Matrix.ratGcd_pos_iff D).mpr hD)
      ((Matrix.ratGcd_pos_iff A).mpr hA)) (Nat.cast_pos.mpr hg))
  obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr (intGcd_primPart_transpose_mul_dvd_det hD01 hA)
  let m : ℤ := (A.primPart 1 0 - A.primPart 0 1) * k
  have hAent : ∀ a b : Fin 2, A.ratGcd * A.primPart a b = A a b := fun a b ↦ by
    simpa using congr_arg (fun Z : Matrix (Fin 2) (Fin 2) ℚ ↦ Z a b) A.ratGcd_smul_primPart
  have hden_dvd_qQ : ((Φ * (D.primPart.det : ℚ) * D.ratGcd).den : ℤ) ∣ (Q.ratGcd.den : ℤ) := by
    rw [show Φ * (D.primPart.det : ℚ) * D.ratGcd = Q.ratGcd * (m : ℚ) by
      rw [← hΦ, ← hAent 1 0, ← hAent 0 1, hk, hQ_ratGcd]; dsimp only [m]; push_cast; ring]
    exact rat_den_dvd_of_mul_int (z := Q.ratGcd.num * m) (by
      push_cast; linear_combination (m : ℚ) * Q.ratGcd.mul_den_eq_num)
  obtain ⟨q', hq'⟩ := Int.gcd_dvd_left (Q.ratGcd.den : ℤ) Q.primPart.det
  have hgne : (Int.gcd (Q.ratGcd.den : ℤ) Q.primPart.det : ℤ) ≠ 0 := (Int.natCast_pos.mpr
    (int_gcd_pos fun h ↦ (Int.natCast_pos.mpr Q.ratGcd.pos).ne' h.1)).ne'
  exact hden_dvd_qQ.trans (dvd_trans ⟨q', div_eq_of_mul hgne (by
    linear_combination (Q.ratGcd.den : ℤ) * hq')⟩ (det_ratPreimageBasis_dvd_of_mul_int Q T hDAT))
/-- Appendix B Theorem 8.9 (`theorem:main theorem for linear vector potential` (1),
`main.tex:1003–1012`). -/
theorem linear_gauge_main_lower_bound {D A : Matrix (Fin 2) (Fin 2) ℚ}
    {T : Matrix (Fin 2) (Fin 2) ℤ} {Φ : ℚ} (hD01 : D 0 1 = 0) (hΦ : A 1 0 - A 0 1 = Φ)
    (hT_pos : 0 < T.det)
    (hDAT : ∀ i j : Fin 2, ((Dᵀ * A * T.map (Int.cast : ℤ → ℚ)) i j).den = 1) :
    ((Φ * (D.primPart.det : ℚ) * D.ratGcd).den : ℤ) ∣ T.det ∧
      ((Φ * (D.primPart.det : ℚ) * D.ratGcd).den : ℤ) ≤ T.det :=
  have h := linear_gauge_den_dvd_det hD01 hΦ hDAT; ⟨h, Int.le_of_dvd hT_pos h⟩
/-- Auxiliary integer `δ₀` (`main.tex:1114`). -/
def linearOptimalDelta0 (D : Matrix (Fin 2) (Fin 2) ℚ) : ℤ :=
  let g₂ : ℤ := Int.gcd (D.primPart 1 0) (D.primPart 1 1); 1 + (D.primPart 1 0 / g₂) *
    Int.gcdA (D.primPart 1 1 / g₂) (Int.coprimePart (D.primPart 1 1 / g₂) (D.primPart 0 0))
/-- Integer `δ` (`main.tex:1017`) coprime to `D̃₁₁`. -/
def linearOptimalDelta (D : Matrix (Fin 2) (Fin 2) ℚ) : ℤ :=
  D.primPart 1 1 * linearOptimalDelta0 D - D.primPart 1 0
/-- Optimal linear-gauge matrix `A` (`main.tex:1021`). -/
def linearOptimalA (D : Matrix (Fin 2) (Fin 2) ℚ) (Φ : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let d₁₁ := D.primPart 0 0; let δ := linearOptimalDelta D; Φ • (mat2 (δ * Int.gcdA d₁₁ δ)
    (-δ * Int.gcdB d₁₁ δ) (d₁₁ * Int.gcdA d₁₁ δ) (-d₁₁ * Int.gcdB d₁₁ δ)).map (Int.cast : ℤ → ℚ)
/-- Optimal magnetic superlattice matrix `T` (`main.tex:1023–1026`). -/
def linearOptimalT (D : Matrix (Fin 2) (Fin 2) ℚ) (Φ : ℚ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let d₁₁ := D.primPart 0 0; let δ := linearOptimalDelta D; mat2 d₁₁ (Int.gcdB d₁₁ δ) (-δ)
    (Int.gcdA d₁₁ δ) * mat2 ((Φ * (D.primPart.det : ℚ) * D.ratGcd).den : ℤ) 0 0 1
/-- Appendix B Theorem 8.9 (2) (`main.tex:1016–1029, 1094`): optimal `(A, T)` construction. -/
theorem linear_gauge_optimal_spec {D : Matrix (Fin 2) (Fin 2) ℚ} (hD01 : D 0 1 = 0)
    (hD_det : D.det ≠ 0) (Φ : ℚ) : Int.gcd (linearOptimalDelta D) (D.primPart 0 0) = 1 ∧
      (linearOptimalA D Φ) 1 0 - (linearOptimalA D Φ) 0 1 = Φ ∧ (∀ i j : Fin 2, ((Dᵀ *
        linearOptimalA D Φ * (linearOptimalT D Φ).map (Int.cast : ℤ → ℚ)) i j).den = 1) ∧
      (linearOptimalT D Φ).det = ((Φ * (D.primPart.det : ℚ) * D.ratGcd).den : ℤ) ∧
      0 < (linearOptimalT D Φ).det := by
  have hD_ne : D ≠ 0 := by rintro rfl; simp at hD_det
  have hDt01 : D.primPart 0 1 = 0 := by
    rw [Matrix.primPart_def, map_apply, clearDen_def, of_apply, hD01]; simp
  have hDt_det_eq : D.primPart.det = D.primPart 0 0 * D.primPart 1 1 := by simp [det_fin_two, hDt01]
  have hDt_det_ne : D.primPart.det ≠ 0 := fun h0 ↦
    hD_det (by rw [det_eq_ratGcd_sq_mul_primPart, h0, Int.cast_zero, mul_zero])
  let d11 := D.primPart 0 0; let d21 := D.primPart 1 0; let d22 := D.primPart 1 1
  have hd11_ne : d11 ≠ 0 := fun h0 ↦ hDt_det_ne (by rw [hDt_det_eq]; simp [d11, h0])
  have hd22_ne : d22 ≠ 0 := fun h0 ↦ hDt_det_ne (by rw [hDt_det_eq]; simp [d22, h0])
  let g2 : ℤ := Int.gcd d21 d22
  have hg2 : (0 : ℤ) < g2 := Int.natCast_pos.mpr (int_gcd_pos fun h ↦ hd22_ne h.2)
  have hg2_d11 : Nat.Coprime (Int.gcd d21 d22) d11.natAbs := Nat.coprime_of_dvd fun _ hp hg pd ↦
    hp.not_dvd_one (Matrix.intGcd_primPart hD_ne ▸ Matrix.intGcd_def D.primPart ▸
      Finset.dvd_gcd fun ⟨i, j⟩ _ ↦ by
        fin_cases i <;> fin_cases j
        exacts [pd, by simp [hDt01], hg.trans (Nat.gcd_dvd_left _ _),
          hg.trans (Nat.gcd_dvd_right _ _)])
  have hcop_δ : Int.gcd (linearOptimalDelta D) d11 = 1 := by
    obtain ⟨b0, hb0⟩ := Int.gcd_dvd_left d21 d22; obtain ⟨c0, hc0⟩ := Int.gcd_dvd_right d21 d22
    have hsub : Int.gcd d11 ((d22 / g2) * linearOptimalDelta0 D - (d21 / g2)) = 1 :=
      linearOptimalDelta0.eq_1 D ▸
        Int.gcd_mul_one_add_mul_gcdA_sub_eq_one hd11_ne (int_gcd_ediv_eq_one fun h ↦ hd22_ne h.2)
    rw [show linearOptimalDelta D = g2 * ((d22 / g2) * linearOptimalDelta0 D - (d21 / g2)) by
      rw [linearOptimalDelta, div_eq_of_mul hg2.ne' hb0, div_eq_of_mul hg2.ne' hc0]
      linear_combination linearOptimalDelta0 D * hc0 - hb0]
    exact ((Int.natAbs_mul g2 _ ▸ Int.natAbs_natCast (Int.gcd d21 d22) ▸ Nat.Coprime.mul_left
      hg2_d11 (Nat.Coprime.symm hsub)) : Nat.Coprime (g2 * _).natAbs d11.natAbs).gcd_eq_one
  let δ := linearOptimalDelta D; let u := Int.gcdA d11 δ; let v := Int.gcdB d11 δ
  have hbez : d11 * u + δ * v = 1 := by
    have h := (Int.gcd_eq_gcd_ab d11 δ).symm; change d11 * u + δ * v = (Int.gcd d11 δ : ℤ) at h
    rwa [show Int.gcd d11 δ = 1 from (Nat.Coprime.symm hcop_δ).gcd_eq_one, Nat.cast_one] at h
  have hbez_q : (d11 : ℚ) * u + δ * v = 1 := by exact_mod_cast hbez
  let r : ℚ := Φ * (D.primPart.det : ℚ) * D.ratGcd; have hr_mul := r.mul_den_eq_num
  have hdet_T : (linearOptimalT D Φ).det = (r.den : ℤ) := by
    rw [linearOptimalT, det_mul, det_mat2, det_mat2]
    change (d11 * u - v * -δ) * ((r.den : ℤ) * 1 - 0 * 0) = r.den; linear_combination r.den * hbez
  refine ⟨hcop_δ, by rw [linearOptimalA]; simp; linear_combination Φ * hbez_q,
    fun i j ↦ ?_, hdet_T, hdet_T ▸ Int.natCast_pos.mpr r.pos⟩
  have hAT : linearOptimalA D Φ * (linearOptimalT D Φ).map (Int.cast : ℤ → ℚ) =
      Φ • mat2 ((δ : ℚ) * r.den) 0 ((d11 : ℚ) * r.den) 0 := by
    rw [linearOptimalA, linearOptimalT, int_map_mul, map_mat2, map_mat2, map_mat2, smul_mul_assoc,
      mat2_mul, mat2_mul]; congr 1; simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast,
      Int.cast_zero, Int.cast_one]; dsimp only [d11, δ, u, v] at hbez_q ⊢; congr 1
    exacts [by linear_combination δ * r.den * hbez_q, by ring,
      by linear_combination d11 * r.den * hbez_q, by ring]
  rw [show Dᵀ * linearOptimalA D Φ * (linearOptimalT D Φ).map (Int.cast : ℤ → ℚ) =
      mat2 ((r.num * linearOptimalDelta0 D : ℤ) : ℚ) 0 (r.num : ℚ) 0 by
    rw [Matrix.mul_assoc, hAT]; conv_lhs => arg 1; rw [← Matrix.ratGcd_smul_primPart D]
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, show
      (D.primPart.map (Int.cast : ℤ → ℚ))ᵀ = mat2 (d11 : ℚ) d21 0 d22 by ext a b; fin_cases a <;>
        fin_cases b <;> simp [d11, d21, d22, hDt01], mat2_mul]
    have hrow0 : (d11 : ℚ) * δ + d21 * d11 = D.primPart.det * linearOptimalDelta0 D := by
      exact_mod_cast (by rw [hDt_det_eq]; dsimp only [δ]; rw [linearOptimalDelta]; ring :
        d11 * δ + d21 * d11 = D.primPart.det * linearOptimalDelta0 D)
    have hrow1 : (d22 : ℚ) * d11 = D.primPart.det := by
      exact_mod_cast (by rw [hDt_det_eq]; ring : d22 * d11 = D.primPart.det)
    ext a b; fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.smul_apply, smul_eq_mul, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one,
      mul_zero, add_zero, zero_mul, zero_add]
    · simp only [Int.cast_mul]; linear_combination (D.ratGcd * Φ * r.den) * hrow0 +
        linearOptimalDelta0 D * hr_mul
    · linear_combination (D.ratGcd * Φ * r.den) * hrow1 + hr_mul]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one, Rat.den_intCast, Rat.den_zero]
/-- Real-matrix rationality (`main.tex:125–127`): `Dᵀ A T ∈ ℤ^{2×2}` forces `A, Φ` rational. -/
theorem real_linear_gauge_exists_rat {D : Matrix (Fin 2) (Fin 2) ℚ} (hD : D.det ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) ℝ} {T : Matrix (Fin 2) (Fin 2) ℤ} (hT : T.det ≠ 0) (hDAT : ∀ i j :
      Fin 2, ∃ z : ℤ, (((D.map (Rat.cast : ℚ → ℝ))ᵀ * A * intMatToReal T) i j) = z) :
    (∃ A_rat : Matrix (Fin 2) (Fin 2) ℚ, A = A_rat.map (Rat.cast : ℚ → ℝ)) ∧
      (∃ Φ_rat : ℚ, A 1 0 - A 0 1 = (Φ_rat : ℝ)) := by
  choose Z hZ using hDAT; let T_rat : Matrix (Fin 2) (Fin 2) ℚ := T.map Int.cast
  let A_rat := (Dᵀ)⁻¹ * (Matrix.of Z).map Int.cast * T_rat⁻¹
  have hm : ∀ X Y : Matrix (Fin 2) (Fin 2) ℚ, (X * Y).map (Rat.cast : ℚ → ℝ) =
      X.map Rat.cast * Y.map Rat.cast := fun _ _ ↦ by ext i j; simp [Matrix.mul_apply]
  have hDinv := congr_arg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.nonsing_inv_mul Dᵀ
    (isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])))
  have hTinv := congr_arg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.mul_nonsing_inv T_rat
    (isUnit_iff_ne_zero.mpr (by
      rw [show T_rat.det = T.det by simpa using ((Int.castRingHom ℚ).map_det T).symm]
      exact Int.cast_ne_zero.mpr hT)))
  rw [hm, Matrix.map_one (Rat.cast : ℚ → ℝ) Rat.cast_zero Rat.cast_one] at hDinv hTinv
  have hA : A = A_rat.map (Rat.cast : ℚ → ℝ) := by
    rw [show A_rat.map (Rat.cast : ℚ → ℝ) = Dᵀ⁻¹.map Rat.cast * ((D.map Rat.cast)ᵀ * A *
        intMatToReal T) * T_rat⁻¹.map Rat.cast by
      dsimp only [A_rat]; rw [hm, hm]; congr 2; ext i j; simpa using (hZ i j).symm,
      show (D.map (Rat.cast : ℚ → ℝ))ᵀ = Dᵀ.map Rat.cast by ext i j; simp,
      show intMatToReal T = T_rat.map Rat.cast by ext i j; simp [T_rat]]
    simp only [← Matrix.mul_assoc]; rw [hDinv, Matrix.one_mul, Matrix.mul_assoc, hTinv, mul_one]
  exact ⟨⟨A_rat, hA⟩, ⟨A_rat 1 0 - A_rat 0 1, by rw [hA]; simp⟩⟩
/-- Real-matrix linear-gauge lower bound (`main.tex:125–127, 1012`, Theorem 8.9 (1)). -/
theorem real_linear_gauge_lower_bound {D : Matrix (Fin 2) (Fin 2) ℚ} (hD01 : D 0 1 = 0)
    (hD : D.det ≠ 0) {A : Matrix (Fin 2) (Fin 2) ℝ} {T : Matrix (Fin 2) (Fin 2) ℤ} {Φ : ℚ}
    (hΦ : A 1 0 - A 0 1 = (Φ : ℝ)) (hT_pos : 0 < T.det) (hDAT : ∀ i j : Fin 2,
      ∃ z : ℤ, (((D.map (Rat.cast : ℚ → ℝ))ᵀ * A * intMatToReal T) i j) = z) :
    ((Φ * (D.primPart.det : ℚ) * D.ratGcd).den : ℤ) ∣ T.det ∧
      ((Φ * (D.primPart.det : ℚ) * D.ratGcd).den : ℤ) ≤ T.det := by
  obtain ⟨⟨A_rat, rfl⟩, _⟩ := real_linear_gauge_exists_rat hD hT_pos.ne' hDAT
  exact linear_gauge_main_lower_bound hD01 (Rat.cast_injective (α := ℝ) (by simpa using hΦ))
    hT_pos fun i j ↦ (rat_den_eq_one_iff _).mpr <| (hDAT i j).imp fun z hz ↦
      Rat.cast_injective (α := ℝ) (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hz)

/-! ### Section 3: Commensurability, `D`-Parameterization & Landau-Like Gauge -/
/-- Commensurability necessity (`main.tex:119`;
`Papers/arxiv_2410_11909/README.md` (`## Formalization Notes`, Item 3)): `zRank S ≤ 2`. -/
theorem zRank_le_two_of_linear_commensurable {S : Set (Fin 2 → ℝ)} {A : Matrix (Fin 2) (Fin 2) ℝ}
    {T : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det ≠ 0) (hT : T.det ≠ 0)
    (hcomm : ∀ R ∈ S, ∀ a : Fin 2, ∃ z : ℤ, ((intMatToReal T)ᵀ *ᵥ (Aᵀ *ᵥ R)) a = z) :
    Module.Finite ℤ (zSpan S) ∧ zRank S ≤ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (intMatToReal T)ᵀ * Aᵀ
  have hM_det : M.det ≠ 0 := by simp [M, det_intMatToReal, hT, hA]
  choose g hg using fun v : zSpan S ↦ (Submodule.span_induction (fun R hR ↦
    let ⟨u, hu⟩ := Classical.axiomOfChoice (hcomm R hR)
    ⟨u, by ext a; dsimp only [M]; rw [← mulVec_mulVec, hu a, intVecToReal_apply]⟩) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x + y, by rw [mulVec_add, hx, hy, intVecToReal_add]⟩)
    (fun c _ _ ⟨x, hx⟩ ↦ ⟨c • x, by rw [mulVec_smul, hx, intVecToReal_zsmul]⟩)
    ((mem_zSpan_iff).mp v.2) : ∃ u : Fin 2 → ℤ, M *ᵥ v.1 = intVecToReal u)
  let f : zSpan S →ₗ[ℤ] (Fin 2 → ℤ) := {
    toFun := g
    map_add' := fun x y ↦ intVecToReal_injective (by
      rw [intVecToReal_add, ← hg x, ← hg y, ← hg (x + y), Submodule.coe_add, mulVec_add])
    map_smul' := fun c x ↦ intVecToReal_injective (by
      rw [RingHom.id_apply, intVecToReal_zsmul, ← hg (c • x), ← hg x, SetLike.val_smul,
        ← Int.cast_smul_eq_zsmul ℝ c, ← Int.cast_smul_eq_zsmul ℝ c, mulVec_smul]) }
  have hf : Function.Injective f := fun x y hxy ↦ Subtype.ext (sub_eq_zero.mp (by
    rw [← one_mulVec (x.1 - y.1), ← nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det),
      ← mulVec_mulVec, mulVec_sub, hg x, hg y, show g x = g y from hxy, sub_self, mulVec_zero]))
  exact ⟨Module.Finite.of_injective f hf, zRank_def S ▸ (LinearMap.finrank_le_finrank_of_injective
    hf).trans_eq (by simp)⟩
/-- Connected commensurable crystals have exact `zRank S = 2` (`main.tex:119`). -/
theorem zRank_eq_two_of_linear_commensurable {S : Set (Fin 2 → ℝ)} {A : Matrix (Fin 2) (Fin 2) ℝ}
    {T : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det ≠ 0) (hT : T.det ≠ 0)
    (hcomm : ∀ R ∈ S, ∀ a : Fin 2, ∃ z : ℤ, ((intMatToReal T)ᵀ *ᵥ (Aᵀ *ᵥ R)) a = z)
    (hbasis : ∀ a : Fin 2, intVecToReal (TightBindingCrystal.stdIntVec a) ∈ zSpan S) :
    zRank S = 2 := by
  have ⟨_, hle⟩ := zRank_le_two_of_linear_commensurable hA hT hcomm
  let e : (Fin 2 → ℤ) →ₗ[ℤ] zSpan S := {
    toFun := fun u ↦ ⟨intVecToReal u, (show intVecToReal u = u 0 • intVecToReal
        (TightBindingCrystal.stdIntVec 0) + u 1 • intVecToReal (TightBindingCrystal.stdIntVec 1)
      from by ext i; fin_cases i <;> simp) ▸ add_mem (smul_mem _ _ (hbasis 0))
        (smul_mem _ _ (hbasis 1))⟩
    map_add' := fun _ _ ↦ Subtype.ext (intVecToReal_add _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (intVecToReal_zsmul _ _) }
  exact le_antisymm hle (zRank_def S ▸ (show (2 : ℕ) = Module.finrank ℤ (Fin 2 → ℤ) by
    simp).trans_le (LinearMap.finrank_le_finrank_of_injective (f := e)
      fun _ _ h ↦ intVecToReal_injective (congr_arg Subtype.val h)))
/-- Equivalence of `∀ R ∈ S, Tᵀ Aᵀ R ∈ ℤ²` and `Dᵀ A T ∈ ℤ^{2×2}` (`main.tex:110, 124–126`,
Appendix B Theorem 8.1 (1)). -/
theorem linear_commensurable_iff_matrix_int {S : Set (Fin 2 → ℝ)} {D : Matrix (Fin 2) (Fin 2) ℚ}
    (hspan : zSpan S = zSpan (Set.range fun j : Fin 2 ↦ fun i : Fin 2 ↦ (D i j : ℝ)))
    (A : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℤ) :
    (∀ R ∈ S, ∀ a : Fin 2, ∃ z : ℤ, ((intMatToReal T)ᵀ *ᵥ (Aᵀ *ᵥ R)) a = z) ↔
      (∀ j a : Fin 2, ∃ z : ℤ, (((D.map (Rat.cast : ℚ → ℝ))ᵀ * A * intMatToReal T) j a) = z) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (intMatToReal T)ᵀ * Aᵀ
  have hcol : ∀ j a : Fin 2, (M *ᵥ (fun i : Fin 2 ↦ (D i j : ℝ))) a =
      ((D.map (Rat.cast : ℚ → ℝ))ᵀ * A * intMatToReal T) j a := fun j a ↦ by
    simp only [M, mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_two, intMatToReal_apply]; ring
  have hstep : ∀ U : Set (Fin 2 → ℝ), (∀ R ∈ U, ∀ a : Fin 2, ∃ z : ℤ, (M *ᵥ R) a = z) ↔
      (∀ v ∈ zSpan U, ∀ a : Fin 2, ∃ z : ℤ, (M *ᵥ v) a = z) := fun U ↦
    ⟨fun h v hv ↦ Submodule.span_induction h (fun _ ↦ ⟨0, by simp⟩) (fun _ _ _ _ hx hy a ↦
        let ⟨x, hx⟩ := hx a; let ⟨y, hy⟩ := hy a; ⟨x + y, by simp [mulVec_add, hx, hy]⟩)
      (fun c _ _ hx a ↦ let ⟨x, hx⟩ := hx a; ⟨c * x, by
        rw [← Int.cast_smul_eq_zsmul ℝ c, mulVec_smul]; simp [hx]⟩)
      ((mem_zSpan_iff).mp hv), fun h R hR ↦ h R (subset_zSpan U hR)⟩
  simp only [show ∀ R a, ((intMatToReal T)ᵀ *ᵥ (Aᵀ *ᵥ R)) a = (M *ᵥ R) a from
    fun _ _ ↦ by rw [mulVec_mulVec]]; rw [hstep S, hspan, ← hstep]
  exact ⟨fun h j a ↦ by simpa [hcol j a] using h _ ⟨j, rfl⟩ a,
    fun h _ ⟨j, hj⟩ a ↦ by rw [← hj, hcol j a]; exact h j a⟩
/-- Parameterization of the hopping-span generator matrix `D` (`main.tex:120–123`, Table 1). -/
structure HoppingLatticeFactor where
  /-- Positive sublattice scale factor `α > 0`. -/
  α : ℚ
  /-- Positivity proof `0 < α`. -/
  hα : 0 < α
  /-- First diagonal multiplicity `β₁ > 0`. -/
  β₁ : ℕ
  /-- Positivity proof `0 < β₁`. -/
  hβ₁ : 0 < β₁
  /-- Second diagonal multiplicity `β₂ > 0`. -/
  β₂ : ℕ
  /-- Positivity proof `0 < β₂`. -/
  hβ₂ : 0 < β₂
  /-- Coprimality `Nat.Coprime β₁ β₂`. -/
  hβ_cop : Nat.Coprime β₁ β₂
  /-- Shear modulus `γ > 0`. -/
  γ : ℕ
  /-- Positivity proof `0 < γ`. -/
  hγ : 0 < γ
  /-- Lower-triangular shear coefficient `γ₂₁`. -/
  γ₂₁ : ℕ
  /-- Upper-triangular inverse shear coefficient `γ₁₂`. -/
  γ₁₂ : ℕ
  /-- Modular inverse relation `γ₁₂ * γ₂₁ ≡ 1 [MOD γ]`. -/
  hγ_mod : γ₁₂ * γ₂₁ ≡ 1 [MOD γ]
/-- Landau-like matrix `A = [[0, 0], [Φ, 0]]` (`main.tex:166`). -/
def landauMatrix (Φ : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := mat2 0 0 Φ 0
@[simp] lemma landauMatrix_curl (Φ : ℚ) :
    (landauMatrix Φ) 1 0 - (landauMatrix Φ) 0 1 = Φ := by rw [landauMatrix]; simp
namespace HoppingLatticeFactor
/-- Lower-triangular `D = (1 / (α β₁ β₂ γ)) [[β₁, 0], [β₂ γ₂₁, β₂ γ]]` (`main.tex:121`). -/
def paramMatrixD (P : HoppingLatticeFactor) : Matrix (Fin 2) (Fin 2) ℚ :=
  (1 / (P.α * P.β₁ * P.β₂ * P.γ)) • mat2 (P.β₁ : ℚ) 0 (P.β₂ * P.γ₂₁) (P.β₂ * P.γ)
/-- Upper-triangular `D_up = (1 / (α β₁ β₂ γ)) [[β₁ γ, β₁ γ₁₂], [0, β₂]]` (`main.tex:121`). -/
def paramMatrixDUpper (P : HoppingLatticeFactor) : Matrix (Fin 2) (Fin 2) ℚ :=
  (1 / (P.α * P.β₁ * P.β₂ * P.γ)) • mat2 ((P.β₁ : ℚ) * P.γ) (P.β₁ * P.γ₁₂) 0 P.β₂
/-- Primitive integer matrix `[[β₁, 0], [β₂ γ₂₁, β₂ γ]]` of `P.paramMatrixD`. -/
def primIntD (P : HoppingLatticeFactor) : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2 (P.β₁ : ℤ) 0 (P.β₂ * P.γ₂₁) (P.β₂ * P.γ)
lemma coprime_γ₂₁_γ (P : HoppingLatticeFactor) : Nat.Coprime P.γ₂₁ P.γ :=
  Nat.coprime_of_dvd fun _ hp hp1 hp2 ↦ hp.not_dvd_one ((Nat.dvd_mod_iff hp2).mp
    (P.hγ_mod ▸ (Nat.dvd_mod_iff hp2).mpr (dvd_mul_of_dvd_right hp1 _)))
lemma intGcd_primIntD (P : HoppingLatticeFactor) : P.primIntD.intGcd = 1 := by
  have h21 : P.primIntD.intGcd ∣ P.β₂ * P.γ₂₁ := Int.natCast_dvd_natCast.mp (by
    simpa [primIntD, Int.natCast_mul] using Matrix.intGcd_dvd (M := P.primIntD) 1 0)
  have h22 : P.primIntD.intGcd ∣ P.β₂ * P.γ := Int.natCast_dvd_natCast.mp (by
    simpa [primIntD, Int.natCast_mul] using Matrix.intGcd_dvd (M := P.primIntD) 1 1)
  have hg := Nat.dvd_gcd h21 h22; rw [Nat.gcd_mul_left, P.coprime_γ₂₁_γ.gcd_eq_one, mul_one] at hg
  exact Nat.dvd_one.mp (P.hβ_cop.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (by
    simpa [primIntD] using Matrix.intGcd_dvd (M := P.primIntD) 0 0)) hg)
/-- Exact GCD, primitive part, and `|D̃| * gcd D = 1 / α` identity (`main.tex:121, 129`). -/
theorem paramMatrixD_gcd_and_scale (P : HoppingLatticeFactor) :
    P.paramMatrixD 0 1 = 0 ∧ P.paramMatrixD.det ≠ 0 ∧
      P.paramMatrixD.ratGcd = 1 / (P.α * P.β₁ * P.β₂ * P.γ) ∧ P.paramMatrixD.primPart = P.primIntD
      ∧ (P.paramMatrixD.primPart.det : ℚ) * P.paramMatrixD.ratGcd = 1 / P.α := by
  have := P.hα; have := P.hβ₁; have := P.hβ₂; have := P.hγ
  have hr : 0 < 1 / (P.α * P.β₁ * P.β₂ * P.γ) := by positivity
  have hD : P.paramMatrixD = (1 / (P.α * P.β₁ * P.β₂ * P.γ)) • P.primIntD.map Int.cast := by
    rw [paramMatrixD, primIntD, map_mat2]; congr 1; simp
  have hrat := hD ▸ Matrix.ratGcd_smul_prim_intMatrix P.intGcd_primIntD hr
  have hprim := hD ▸ Matrix.primPart_smul_prim_intMatrix P.intGcd_primIntD hr
  have hdet_p : P.paramMatrixD.primPart.det = (P.β₁ : ℤ) * P.β₂ * P.γ := by
    rw [hprim, primIntD, det_mat2]; ring
  refine ⟨by rw [paramMatrixD]; simp,
    by rw [det_eq_ratGcd_sq_mul_primPart, hrat, hdet_p]; push_cast; positivity, hrat, hprim, by
    rw [hdet_p, hrat]; push_cast; field_simp [P.hα.ne', Nat.cast_ne_zero.mpr P.hβ₁.ne',
      Nat.cast_ne_zero.mpr P.hβ₂.ne', Nat.cast_ne_zero.mpr P.hγ.ne']⟩
/-- Unimodular `SL₂(ℤ)` equivalence between `paramMatrixD` and `paramMatrixDUpper`
(`main.tex:121`). -/
theorem paramMatrixD_span_equiv (P : HoppingLatticeFactor) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧
      P.paramMatrixDUpper = P.paramMatrixD * U.map (Int.cast : ℤ → ℚ) ∧
      zSpan (Set.range fun j : Fin 2 ↦ fun i : Fin 2 ↦ (P.paramMatrixD i j : ℝ)) =
        zSpan (Set.range fun j : Fin 2 ↦ fun i : Fin 2 ↦ (P.paramMatrixDUpper i j : ℝ)) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr P.hγ_mod).symm
  have hk' : (P.γ₁₂ : ℤ) * P.γ₂₁ = P.γ * k + 1 := by
    simp only [Nat.cast_mul, Nat.cast_one] at hk; linear_combination hk
  let U : Matrix (Fin 2) (Fin 2) ℤ := mat2 (P.γ : ℤ) P.γ₁₂ (-P.γ₂₁) (-k)
  have hU_det : U.det = 1 := by dsimp only [U]; rw [det_mat2]; linear_combination hk'
  have hDU : P.paramMatrixDUpper = P.paramMatrixD * U.map (Int.cast : ℤ → ℚ) := by
    rw [paramMatrixDUpper, paramMatrixD, smul_mul_assoc, map_mat2, mat2_mul]; congr 1
    have h1 : (P.γ₁₂ : ℚ) * P.γ₂₁ = P.γ * k + 1 := by exact_mod_cast hk'
    push_cast; congr 1 <;> [ring; ring; ring; linear_combination -(P.β₂ : ℚ) * h1]
  have hcol_le : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℚ) (W : Matrix (Fin 2) (Fin 2) ℤ),
      X = Y * W.map Int.cast → zSpan (Set.range fun j i ↦ (X i j : ℝ)) ≤
        zSpan (Set.range fun j i ↦ (Y i j : ℝ)) := fun X Y W hXY ↦ by
    rw [zSpan_def, zSpan_def, span_le]; rintro _ ⟨j, rfl⟩
    change (fun i ↦ (X i j : ℝ)) ∈ span ℤ (Set.range fun j i ↦ (Y i j : ℝ))
    rw [show (fun i ↦ (X i j : ℝ)) = W 0 j • (fun i ↦ (Y i 0 : ℝ)) +
        W 1 j • (fun i ↦ (Y i 1 : ℝ)) by
      ext i; have hij := congr_arg (fun Z : Matrix (Fin 2) (Fin 2) ℚ ↦ (Z i j : ℝ)) hXY
      simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, Rat.cast_add, Rat.cast_mul,
        Rat.cast_intCast] at hij
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, zsmul_eq_mul, hij]; ring]
    exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩)) (smul_mem _ _ (subset_span ⟨1, rfl⟩))
  refine ⟨U, hU_det, hDU, le_antisymm (hcol_le _ _ U.adjugate ?_) (hcol_le _ _ U hDU)⟩
  rw [hDU, mul_assoc, ← int_map_mul, mul_adjugate, hU_det, one_smul,
    Matrix.map_one (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_one, Matrix.mul_one]
/-- Parameterized integer `δ` in `Eq. eq: Linear A,T` (`main.tex:135`). -/
def paramDelta (P : HoppingLatticeFactor) : ℤ :=
  (P.β₂ : ℤ) * (P.γ * (1 + P.γ₂₁ * Int.gcdA P.γ (Int.coprimePart P.γ P.β₁)) - P.γ₂₁)
/-- Parameterized optimal linear-gauge matrix `A` (`Eq. eq: Linear A,T`, `main.tex:131`). -/
def paramLinearA (P : HoppingLatticeFactor) (Φ : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let δ := P.paramDelta; let u := Int.gcdA P.β₁ δ; let v := Int.gcdB P.β₁ δ
  Φ • (mat2 (δ * u) (-δ * v) (P.β₁ * u) (-(P.β₁ : ℤ) * v)).map (Int.cast : ℤ → ℚ)
/-- Parameterized optimal MUC matrix `T` (`Eq. eq: Linear A,T`, `main.tex:133`). -/
def paramLinearT (P : HoppingLatticeFactor) (Φ : ℚ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let δ := P.paramDelta; let u := Int.gcdA P.β₁ δ; let v := Int.gcdB P.β₁ δ
  mat2 (P.β₁ : ℤ) v (-δ) u * mat2 ((Φ / P.α).den : ℤ) 0 0 1
/-- Section 3 lower bound and optimality (`main.tex:129–136`, Eq. `eq: Linear A,T`,
Appendix B Theorem 8.9). -/
theorem paramLinear_optimal_and_lower_bound (P : HoppingLatticeFactor) (Φ : ℚ) (N_atom : ℕ) :
    (∀ (A : Matrix (Fin 2) (Fin 2) ℚ) (T : Matrix (Fin 2) (Fin 2) ℤ), A 1 0 - A 0 1 = Φ →
        0 < T.det →
        (∀ i j : Fin 2, ((P.paramMatrixDᵀ * A * T.map (Int.cast : ℤ → ℚ)) i j).den = 1) →
        (((Φ / P.α).den : ℤ) ∣ T.det ∧ ((Φ / P.α).den : ℤ) ≤ T.det ∧
          (N_atom : ℤ) * ((Φ / P.α).den : ℤ) ∣ (N_atom : ℤ) * T.det)) ∧
      Int.gcd P.paramDelta (P.β₁ : ℤ) = 1 ∧ (P.paramLinearA Φ) 1 0 - (P.paramLinearA Φ) 0 1 = Φ ∧
      (∀ i j : Fin 2, ((P.paramMatrixDᵀ * P.paramLinearA Φ *
          (P.paramLinearT Φ).map (Int.cast : ℤ → ℚ)) i j).den = 1) ∧
      (P.paramLinearT Φ).det = ((Φ / P.α).den : ℤ) ∧
      (N_atom : ℤ) * (P.paramLinearT Φ).det = (N_atom : ℤ) * ((Φ / P.α).den : ℤ) ∧
      0 < (P.paramLinearT Φ).det := by
  obtain ⟨hD01, hD_det, _, hprim, hscale⟩ := P.paramMatrixD_gcd_and_scale
  have hΦ_s : Φ * (P.paramMatrixD.primPart.det : ℚ) * P.paramMatrixD.ratGcd = Φ / P.α := by
    rw [mul_assoc, hscale, mul_one_div]
  have hδ_eq : linearOptimalDelta P.paramMatrixD = P.paramDelta := by
    rw [linearOptimalDelta, linearOptimalDelta0, hprim, primIntD, paramDelta]
    simp only [mat2_one_zero, mat2_one_one, mat2_zero_zero]
    have hg2 : Int.gcd ((P.β₂ : ℤ) * P.γ₂₁) ((P.β₂ : ℤ) * P.γ) = P.β₂ := by
      change Nat.gcd ((P.β₂ : ℤ) * P.γ₂₁).natAbs ((P.β₂ : ℤ) * P.γ).natAbs = P.β₂
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
        Int.natAbs_natCast, Nat.gcd_mul_left, P.coprime_γ₂₁_γ.gcd_eq_one, mul_one]
    have hβ₂ : (P.β₂ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr P.hβ₂.ne'
    rw [hg2, Int.mul_ediv_cancel_left _ hβ₂, Int.mul_ediv_cancel_left _ hβ₂]; ring
  obtain ⟨hcop, hcurl, hint, hdet, hpos⟩ := linear_gauge_optimal_spec hD01 hD_det Φ
  rw [hδ_eq, hprim, primIntD, mat2_zero_zero] at hcop
  rw [show linearOptimalA P.paramMatrixD Φ = P.paramLinearA Φ by
    rw [linearOptimalA, paramLinearA, hδ_eq, hprim, primIntD, mat2_zero_zero]] at hcurl hint
  rw [show linearOptimalT P.paramMatrixD Φ = P.paramLinearT Φ by rw [linearOptimalT, paramLinearT,
    hδ_eq, hΦ_s, hprim, primIntD, mat2_zero_zero]] at hint hdet hpos
  rw [hΦ_s] at hdet; refine ⟨fun A T hΦ hT hDAT ↦ ?_, hcop, hcurl, hint, hdet, by rw [hdet], hpos⟩
  have h := hΦ_s ▸ linear_gauge_main_lower_bound hD01 hΦ hT hDAT
  exact ⟨h.1, h.2, mul_dvd_mul_left (N_atom : ℤ) h.1⟩
/-- Optimal MUC matrix `T = diag(q_{Φ / (α β₁ γ)}, 1)` for Landau-like gauge (`main.tex:172`). -/
def landauOptimalT (P : HoppingLatticeFactor) (Φ : ℚ) : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2 ((Φ / (P.α * P.β₁ * P.γ)).den : ℤ) 0 0 1
/-- Section 3.1 Landau-like gauge (`main.tex:169–175`, Appendix B Theorem 8.5 (2)). -/
theorem landau_gauge_spec (P : HoppingLatticeFactor) (Φ : ℚ) :
    let qL : ℕ := (Φ / (P.α * P.β₁ * P.γ)).den
    P.paramMatrixDUpperᵀ * landauMatrix Φ = (Φ / (P.α * P.β₁ * P.γ)) • mat2 0 0 1 0 ∧
      (∀ T : Matrix (Fin 2) (Fin 2) ℤ, (∀ i j : Fin 2,
          ((P.paramMatrixDUpperᵀ * landauMatrix Φ * T.map (Int.cast : ℤ → ℚ)) i j).den = 1) ↔
        ((qL : ℤ) ∣ T 0 0 ∧ (qL : ℤ) ∣ T 0 1)) ∧
      (∀ T : Matrix (Fin 2) (Fin 2) ℤ, 0 < T.det → (∀ i j : Fin 2,
          ((P.paramMatrixDUpperᵀ * landauMatrix Φ * T.map (Int.cast : ℤ → ℚ)) i j).den = 1) →
        ((qL : ℤ) ∣ T.det ∧ (qL : ℤ) ≤ T.det)) ∧
      (∀ i j : Fin 2, ((P.paramMatrixDUpperᵀ * landauMatrix Φ *
          (P.landauOptimalT Φ).map (Int.cast : ℤ → ℚ)) i j).den = 1) ∧
      (P.landauOptimalT Φ).det = (qL : ℤ) ∧ 0 < (P.landauOptimalT Φ).det := by
  intro qL; let r : ℚ := Φ / (P.α * P.β₁ * P.γ)
  have hprod : P.paramMatrixDUpperᵀ * landauMatrix Φ = r • mat2 0 0 1 0 := by
    rw [paramMatrixDUpper, landauMatrix, transpose_smul, transpose_mat2, smul_mul_assoc, mat2_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [r]; field_simp [Nat.cast_ne_zero.mpr P.hβ₂.ne']
  have hiff : ∀ T : Matrix (Fin 2) (Fin 2) ℤ, (∀ i j : Fin 2, ((P.paramMatrixDUpperᵀ *
      landauMatrix Φ * T.map (Int.cast : ℤ → ℚ)) i j).den = 1) ↔
      ((qL : ℤ) ∣ T 0 0 ∧ (qL : ℤ) ∣ T 0 1) := fun T ↦ by
    rw [show P.paramMatrixDUpperᵀ * landauMatrix Φ * T.map (Int.cast : ℤ → ℚ) =
        mat2 0 0 (r * (T 0 0 : ℚ)) (r * (T 0 1 : ℚ)) by
      rw [hprod]; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]]
    exact ⟨fun h ↦ ⟨(rat_mul_int_den_eq_one_iff r _).mp (by simpa using h 1 0),
        (rat_mul_int_den_eq_one_iff r _).mp (by simpa using h 1 1)⟩,
      fun ⟨h0, h1⟩ i j ↦ by fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
        Fin.isValue, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one] <;>
        [rfl; rfl; exact (rat_mul_int_den_eq_one_iff r _).mpr h0;
          exact (rat_mul_int_den_eq_one_iff r _).mpr h1]⟩
  refine ⟨hprod, hiff, fun T hT hDAT ↦ ?_, by rw [hiff]; simp [landauOptimalT, qL],
    by rw [landauOptimalT, det_mat2]; ring,
    by rw [landauOptimalT, det_mat2]; have : (0 : ℤ) < qL := Int.natCast_pos.mpr r.pos; omega⟩
  obtain ⟨h0, h1⟩ := (hiff T).mp hDAT; have hdvd : (qL : ℤ) ∣ T.det :=
    det_fin_two T ▸ dvd_sub (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)
  exact ⟨hdvd, Int.le_of_dvd hT hdvd⟩
end HoppingLatticeFactor

/-! ### Table 1 Concrete Crystals: Square, Triangular, Honeycomb & Kagome (`main.tex:140–186`) -/
private def hexV : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 (1 / 2) 0 (Real.sqrt 3 / 2)
private lemma det_hexV_pos : 0 < hexV.det := by
  rw [hexV, det_mat2]; have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num); linarith
private lemma hopDisp_eq_of_atomPos {C : TightBindingCrystal} {m : Fin C.N_hop} {p q : Fin 2 → ℝ}
    (hd : C.atomPos (C.bonds m).dst = C.V *ᵥ p) (hs : C.atomPos (C.bonds m).src = C.V *ᵥ q) :
    C.hopDisp m = intVecToReal (C.bonds m).delta + (p - q) := by
  rw [TightBindingCrystal.hopDisp_def, hd, hs, ← mulVec_sub, mulVec_mulVec, nonsing_inv_mul C.V
    (isUnit_iff_ne_zero.mpr C.hV.ne'), one_mulVec]
private lemma zSpan_hopSet_eq_colSpan (C : TightBindingCrystal) (P : HoppingLatticeFactor)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j : Fin 2, (P.paramMatrixD i j : ℝ) = M i j)
    (hbond : ∀ m : Fin C.N_hop, ∃ a b : ℤ, ∀ i : Fin 2, C.hopDisp m i = a * M i 0 + b * M i 1)
    (hc0 : (fun i ↦ M i 0) ∈ zSpan C.hopSet) (hc1 : (fun i ↦ M i 1) ∈ zSpan C.hopSet) :
    zSpan C.hopSet = zSpan (Set.range fun j i ↦ (P.paramMatrixD i j : ℝ)) := by
  rw [zSpan_def, zSpan_def]; refine le_antisymm (span_le.mpr fun x hx ↦ ?_) (span_le.mpr ?_)
  · rw [TightBindingCrystal.hopSet_def] at hx; obtain ⟨m, rfl⟩ := hx; obtain ⟨a, b, hm⟩ := hbond m
    rw [show C.hopDisp m = a • (fun i ↦ (P.paramMatrixD i 0 : ℝ)) + b • (fun i ↦
      (P.paramMatrixD i 1 : ℝ)) by ext i; simp [hM, hm i]]
    exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩)) (smul_mem _ _ (subset_span ⟨1, rfl⟩))
  · rintro _ ⟨j, rfl⟩; rw [SetLike.mem_coe, ← zSpan_def]; change (fun i ↦
      (P.paramMatrixD i j : ℝ)) ∈ zSpan C.hopSet; rw [show (fun i ↦ (P.paramMatrixD i j : ℝ)) =
      fun i ↦ M i j from funext (hM · j)]; fin_cases j <;> [exact hc0; exact hc1]
/-- Table 1 Row 1 (`main.tex:148`): square lattice parameters `(1, 1, 1, 1, 0, 0)`. -/
def squareFactor : HoppingLatticeFactor :=
  ⟨1, one_pos, 1, one_pos, 1, one_pos, Nat.coprime_one_left 1, 1, one_pos, 0, 0, by decide⟩
private lemma zSpan_hopSet_eq_square (C : TightBindingCrystal) (hz : ∀ n, C.atomPos n = 0)
    (hN : 2 ≤ C.N_hop) (hd0 : (C.bonds ⟨0, by omega⟩).delta = ![1, 0])
    (hd1 : (C.bonds ⟨1, by omega⟩).delta = ![0, 1]) : zSpan C.hopSet = zSpan
      (Set.range fun j : Fin 2 ↦ fun i : Fin 2 ↦ (squareFactor.paramMatrixD i j : ℝ)) := by
  have hd : ∀ m, C.hopDisp m = intVecToReal (C.bonds m).delta := fun m ↦ by
    rw [TightBindingCrystal.hopDisp_def, hz, hz, sub_self, mulVec_zero, add_zero]
  have hcol : ∀ j (m : Fin C.N_hop), (C.bonds m).delta = ![if j = 0 then 1 else 0,
      if j = 1 then 1 else 0] → (fun i ↦ mat2 (1 : ℝ) 0 0 1 i j) ∈ zSpan C.hopSet :=
    fun j m h ↦ (show (fun i ↦ mat2 (1 : ℝ) 0 0 1 i j) = C.hopDisp m by
      ext i; rw [hd, h]; fin_cases i <;> fin_cases j <;> simp) ▸
      subset_zSpan _ (TightBindingCrystal.hopDisp_mem_hopSet _ _)
  exact zSpan_hopSet_eq_colSpan C squareFactor (mat2 1 0 0 1) (fun i j ↦ by
    rw [HoppingLatticeFactor.paramMatrixD, squareFactor]; fin_cases i <;> fin_cases j <;> simp)
    (fun m ↦ ⟨(C.bonds m).delta 0, (C.bonds m).delta 1, fun i ↦ by rw [hd m]; fin_cases i <;>
      simp⟩) (hcol 0 ⟨0, by omega⟩ hd0) (hcol 1 ⟨1, by omega⟩ hd1)
/-- Concrete `TightBindingCrystal` for the 2D square lattice (`N_atom = 1`, `V = I₂`). -/
def squareCrystal : TightBindingCrystal where
  N_atom := 1; N_hop := 2; V := 1; hV := by simp
  atomPos _ := 0; bonds m := if m = 0 then ⟨0, 0, ![1, 0], 1⟩ else ⟨0, 0, ![0, 1], 1⟩
/-- The square crystal hopping span equals the column `ℤ`-span of `squareFactor`. -/
theorem squareCrystal_hopSet_span : zSpan squareCrystal.hopSet = zSpan
    (Set.range fun j : Fin 2 ↦ fun i : Fin 2 ↦ (squareFactor.paramMatrixD i j : ℝ)) :=
  zSpan_hopSet_eq_square squareCrystal (fun _ ↦ rfl) (by decide) rfl rfl
/-- Table 1 Row 2 (`main.tex:150`): triangular lattice parameters `(1, 1, 1, 1, 0, 0)`. -/
def triangularFactor : HoppingLatticeFactor := squareFactor
/-- Concrete `TightBindingCrystal` for the 2D triangular lattice (`N_atom = 1`, `V = hexV`). -/
def triangularCrystal : TightBindingCrystal where
  N_atom := 1; N_hop := 3; V := hexV; hV := det_hexV_pos; atomPos _ := 0
  bonds m := if m = 0 then ⟨0, 0, ![1, 0], 1⟩ else if m = 1 then ⟨0, 0, ![0, 1], 1⟩ else
    ⟨0, 0, ![-1, 1], 1⟩
/-- The triangular crystal hopping span equals the column `ℤ`-span of `triangularFactor`. -/
theorem triangularCrystal_hopSet_span : zSpan triangularCrystal.hopSet = zSpan
    (Set.range fun j : Fin 2 ↦ fun i : Fin 2 ↦ (triangularFactor.paramMatrixD i j : ℝ)) :=
  zSpan_hopSet_eq_square triangularCrystal (fun _ ↦ rfl) (by decide) rfl rfl
/-- Table 1 Row 3 (`main.tex:152`): honeycomb lattice parameters `(1, 1, 1, 3, 1, 1)`. -/
def honeycombFactor : HoppingLatticeFactor :=
  ⟨1, one_pos, 1, one_pos, 1, one_pos, Nat.coprime_one_left 1, 3, by decide, 1, 1, by decide⟩
/-- Concrete `TightBindingCrystal` for the 2D honeycomb lattice (`N_atom = 2`). -/
def honeycombCrystal : TightBindingCrystal where
  N_atom := 2; N_hop := 3; V := hexV; hV := det_hexV_pos
  atomPos n := if n = 0 then 0 else hexV *ᵥ ![(1 / 3 : ℝ), (1 / 3 : ℝ)]
  bonds m := if m = 0 then ⟨0, 1, ![0, 0], 1⟩ else if m = 1 then ⟨0, 1, ![-1, 0], 1⟩ else
    ⟨0, 1, ![0, -1], 1⟩
/-- The honeycomb crystal hopping span equals the column `ℤ`-span of `honeycombFactor`. -/
theorem honeycombCrystal_hopSet_span : zSpan honeycombCrystal.hopSet = zSpan
    (Set.range fun j : Fin 2 ↦ fun i : Fin 2 ↦ (honeycombFactor.paramMatrixD i j : ℝ)) := by
  have hc : ∀ m, honeycombCrystal.hopDisp m = intVecToReal (honeycombCrystal.bonds m).delta +
      ![(1 / 3 : ℝ), 1 / 3] := fun ⟨k, hk⟩ ↦ by
    have : k < 3 := hk; simpa only [sub_zero] using hopDisp_eq_of_atomPos (C := honeycombCrystal)
      (m := ⟨k, hk⟩) (p := ![(1 / 3 : ℝ), 1 / 3]) (q := 0) (by interval_cases k <;>
        simp [honeycombCrystal]) (by interval_cases k <;> simp [honeycombCrystal])
  refine zSpan_hopSet_eq_colSpan honeycombCrystal honeycombFactor (mat2 (1 / 3) 0 (1 / 3) 1)
    (fun i j ↦ by rw [HoppingLatticeFactor.paramMatrixD, honeycombFactor]; fin_cases i <;>
      fin_cases j <;> norm_num) (fun ⟨k, hk⟩ ↦ by have : k < 3 := hk; interval_cases k <;>
        [refine ⟨1, 0, ?_⟩; refine ⟨-2, 1, ?_⟩; refine ⟨1, -1, ?_⟩] <;>
        (intro i; rw [hc]; fin_cases i <;> simp [honeycombCrystal] <;> norm_num))
    ((show (fun i ↦ mat2 (1 / 3 : ℝ) 0 (1 / 3) 1 i 0) = honeycombCrystal.hopDisp ⟨0, by decide⟩ by
      ext i; rw [hc]; fin_cases i <;> simp [honeycombCrystal]) ▸
      subset_zSpan _ (TightBindingCrystal.hopDisp_mem_hopSet _ _))
    ((show (fun i ↦ mat2 (1 / 3 : ℝ) 0 (1 / 3) 1 i 1) = honeycombCrystal.hopDisp ⟨0, by decide⟩ -
        honeycombCrystal.hopDisp ⟨2, by decide⟩ by
      ext i; rw [Pi.sub_apply, hc, hc]; fin_cases i <;> simp [honeycombCrystal]) ▸
      sub_mem (subset_zSpan _ (TightBindingCrystal.hopDisp_mem_hopSet _ _))
        (subset_zSpan _ (TightBindingCrystal.hopDisp_mem_hopSet _ _)))
/-- Honeycomb 3× Landau-gauge penalty and Figure 2(a,b) benchmark (`main.tex:176, 183`). -/
theorem honeycomb_landau_threefold_penalty (Φ : ℚ) :
    (¬ (3 : ℤ) ∣ Φ.num → ∀ T : Matrix (Fin 2) (Fin 2) ℤ, 0 < T.det → (∀ i j : Fin 2,
        ((honeycombFactor.paramMatrixDUpperᵀ * landauMatrix Φ * T.map (Int.cast : ℤ → ℚ)) i j).den
          = 1) → ((3 * Φ.den : ℤ) ∣ T.det ∧ (3 * Φ.den : ℤ) ≤ T.det)) ∧
      (honeycombFactor.paramLinearT Φ).det = (Φ.den : ℤ) ∧
      (honeycombFactor.landauOptimalT (1 / 2)).det = 6 ∧
      (∀ i j : Fin 2, ((honeycombFactor.paramMatrixDUpperᵀ * mat2 (1 : ℚ) 0 (1 / 2) 0 *
          (mat2 (2 : ℤ) 0 0 1).map (Int.cast : ℤ → ℚ)) i j).den = 1) ∧
      (mat2 (1 : ℚ) 0 (1 / 2) 0) 1 0 - (mat2 (1 : ℚ) 0 (1 / 2) 0) 0 1 = 1 / 2 ∧
      (mat2 (2 : ℤ) 0 0 1).det = 2 := by
  have hsc : honeycombFactor.α * honeycombFactor.β₁ * honeycombFactor.γ = 3 := by
    simp [honeycombFactor]
  refine ⟨fun hndvd T hT hDAT ↦ ?_, by simpa [honeycombFactor] using
      (honeycombFactor.paramLinear_optimal_and_lower_bound Φ honeycombCrystal.N_atom).2.2.2.2.1,
    by rw [HoppingLatticeFactor.landauOptimalT, det_mat2, hsc]; norm_num, fun i j ↦ ?_,
    by norm_num, by simp⟩
  · have h := (honeycombFactor.landau_gauge_spec Φ).2.2.1 T hT hDAT
    rw [hsc, (by simpa using rat_div_nat_den_of_not_dvd Nat.prime_three hndvd :
      (Φ / (3 : ℚ)).den = 3 * Φ.den)] at h; exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · rw [show honeycombFactor.paramMatrixDUpper = mat2 1 (1 / 3) 0 (1 / 3) by
        rw [HoppingLatticeFactor.paramMatrixDUpper, honeycombFactor]; ext a b; fin_cases a <;>
        fin_cases b <;> norm_num, transpose_mat2, map_mat2, mat2_mul, mat2_mul]
    fin_cases i <;> fin_cases j <;> simp; norm_num
/-- Table 1 Row 4 (`main.tex:154`): kagome lattice parameters `(2, 1, 1, 1, 0, 0)`. -/
def kagomeFactor : HoppingLatticeFactor :=
  ⟨2, by norm_num, 1, one_pos, 1, one_pos, Nat.coprime_one_left 1, 1, one_pos, 0, 0, by decide⟩
/-- Concrete `TightBindingCrystal` for the 2D kagome lattice (`N_atom = 3`). -/
def kagomeCrystal : TightBindingCrystal where
  N_atom := 3; N_hop := 6; V := hexV; hV := det_hexV_pos; atomPos n :=
    if n = 0 then 0 else if n = 1 then hexV *ᵥ ![(1 / 2 : ℝ), 0] else hexV *ᵥ ![0, (1 / 2 : ℝ)]
  bonds m := match m.1 with
    | 0 => ⟨0, 1, ![0, 0], 1⟩ | 1 => ⟨1, 0, ![1, 0], 1⟩ | 2 => ⟨0, 2, ![0, 0], 1⟩
    | 3 => ⟨2, 0, ![0, 1], 1⟩ | 4 => ⟨1, 2, ![0, 0], 1⟩ | _ => ⟨2, 1, ![-1, 1], 1⟩
/-- The kagome crystal hopping span equals the column `ℤ`-span of `kagomeFactor` (`D = I₂/2`). -/
theorem kagomeCrystal_hopSet_span : zSpan kagomeCrystal.hopSet = zSpan
    (Set.range fun j : Fin 2 ↦ fun i : Fin 2 ↦ (kagomeFactor.paramMatrixD i j : ℝ)) := by
  let posVec : Fin 3 → Fin 2 → ℝ := ![0, ![(1 / 2 : ℝ), 0], ![0, 1 / 2]]
  have hatom : ∀ n : Fin kagomeCrystal.N_atom, kagomeCrystal.atomPos n = kagomeCrystal.V *ᵥ
      posVec n := fun ⟨n, hn⟩ ↦ by have : n < 3 := hn; interval_cases n <;>
        simp [kagomeCrystal, posVec]
  have hdisp : ∀ m, kagomeCrystal.hopDisp m = intVecToReal (kagomeCrystal.bonds m).delta +
      (posVec (kagomeCrystal.bonds m).dst - posVec (kagomeCrystal.bonds m).src) :=
    fun m ↦ hopDisp_eq_of_atomPos (hatom _) (hatom _)
  refine zSpan_hopSet_eq_colSpan kagomeCrystal kagomeFactor (mat2 (1 / 2) 0 0 (1 / 2))
    (fun i j ↦ by rw [HoppingLatticeFactor.paramMatrixD, kagomeFactor]; fin_cases i <;>
      fin_cases j <;> norm_num) (fun ⟨k, hk⟩ ↦ by have : k < 6 := hk; interval_cases k <;>
        [refine ⟨1, 0, ?_⟩; refine ⟨1, 0, ?_⟩; refine ⟨0, 1, ?_⟩; refine ⟨0, 1, ?_⟩;
          refine ⟨-1, 1, ?_⟩; refine ⟨-1, 1, ?_⟩] <;> (intro i; rw [hdisp]; fin_cases i <;>
            simp [kagomeCrystal, posVec] <;> norm_num))
    ((show (fun i ↦ mat2 (1 / 2 : ℝ) 0 0 (1 / 2) i 0) = kagomeCrystal.hopDisp ⟨0, by decide⟩ by
      ext i; rw [hdisp]; fin_cases i <;> simp [kagomeCrystal, posVec]) ▸
      subset_zSpan _ (TightBindingCrystal.hopDisp_mem_hopSet _ _))
    ((show (fun i ↦ mat2 (1 / 2 : ℝ) 0 0 (1 / 2) i 1) = kagomeCrystal.hopDisp ⟨2, by decide⟩ by
      ext i; rw [hdisp]; fin_cases i <;> simp [kagomeCrystal, posVec]) ▸
      subset_zSpan _ (TightBindingCrystal.hopDisp_mem_hopSet _ _))
/-- Kagome universal 2× linear-gauge lower bound & Figure 2(c) benchmark (`main.tex:154, 183`). -/
theorem kagome_linear_gauge_twofold_bound (Φ : ℚ) :
    (∀ (A : Matrix (Fin 2) (Fin 2) ℚ) (T : Matrix (Fin 2) (Fin 2) ℤ), A 1 0 - A 0 1 = Φ →
        0 < T.det → (∀ i j : Fin 2, ((kagomeFactor.paramMatrixDᵀ * A *
          T.map (Int.cast : ℤ → ℚ)) i j).den = 1) → (((Φ / 2).den : ℤ) ∣ T.det ∧
          ((Φ / 2).den : ℤ) ≤ T.det)) ∧
      (¬ (2 : ℤ) ∣ Φ.num → ∀ (A : Matrix (Fin 2) (Fin 2) ℚ) (T : Matrix (Fin 2) (Fin 2) ℤ),
        A 1 0 - A 0 1 = Φ → 0 < T.det → (∀ i j : Fin 2, ((kagomeFactor.paramMatrixDᵀ * A *
          T.map (Int.cast : ℤ → ℚ)) i j).den = 1) → ((2 * Φ.den : ℤ) ∣ T.det ∧
          (2 * Φ.den : ℤ) ≤ T.det)) ∧
      (∀ (A : Matrix (Fin 2) (Fin 2) ℚ) (T : Matrix (Fin 2) (Fin 2) ℤ), A 1 0 - A 0 1 = 1 / 2 →
        0 < T.det → (∀ i j : Fin 2, ((kagomeFactor.paramMatrixDᵀ * A *
          T.map (Int.cast : ℤ → ℚ)) i j).den = 1) → ((4 : ℤ) ∣ T.det ∧ (4 : ℤ) ≤ T.det)) ∧
      (kagomeFactor.paramLinearT (1 / 2)).det = 4 := by
  have hOpt := kagomeFactor.paramLinear_optimal_and_lower_bound Φ kagomeCrystal.N_atom
  have hHalf := kagomeFactor.paramLinear_optimal_and_lower_bound (1 / 2) kagomeCrystal.N_atom
  have hα : kagomeFactor.α = 2 := rfl; have hq4 : ((1 / 2 : ℚ) / 2).den = 4 := by norm_num
  refine ⟨fun A T hΦ hT hDAT ↦ ?_, fun hndvd A T hΦ hT hDAT ↦ ?_, fun A T hΦ hT hDAT ↦ ?_,
    by have hd := hHalf.2.2.2.2.1; rw [hα, hq4] at hd; exact hd⟩
  · have h := hOpt.1 A T hΦ hT hDAT; rw [hα] at h; exact ⟨h.1, h.2.1⟩
  · have h := hOpt.1 A T hΦ hT hDAT; rw [hα] at h; rw [show (Φ / 2).den = 2 * Φ.den from by
      simpa using rat_div_nat_den_of_not_dvd Nat.prime_two hndvd] at h
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1⟩
  · have h := hHalf.1 A T hΦ hT hDAT; rw [hα, hq4] at h; exact ⟨h.1, h.2.1⟩
end Papers.arxiv_2410_11909
