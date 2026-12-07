module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2408_15648.RationalMapModels
import PaperLib.NumberTheory.Farey.MoebiusDilation
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Projective Height-Ball Counting, Schanuel's Theorem over `ℚ`, and `ℛ^{(d)}(x)`

Formalizes integer `L^∞` balls and boxes, Weil-height counting on `ℙ^m(ℚ)` and `ℙ^{2d+1}(ℚ)`,
Schanuel's asymptotic over `ℚ` via Möbius inversion, the Schwartz–Zippel zero-set bound on finite
Cartesian products, and the height-ball asymptotic for the degree-`d` rational-map locus
`ℛ^{(d)} ⊆ ℙ^{2d+1}(ℚ)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.intBall`, `Papers.arxiv_2408_15648.projBall`,
  `Papers.arxiv_2408_15648.intBox`, `Papers.arxiv_2408_15648.intBoxSlice`,
  `Papers.arxiv_2408_15648.projBoxSlice`: bounded integer balls/boxes and projective height/box
  slices, with finiteness and cardinality functions.
* `Papers.arxiv_2408_15648.two_mul_projBoxCount_eq_intBoxCount_coprimeLift`,
  `Papers.arxiv_2408_15648.two_mul_projSpaceBallCount_eq`: 2-to-1 relation between coprime
  integer tuples `±Q` and rational projective points.
* `Papers.arxiv_2408_15648.schanuel_projSpaceQ_pow`,
  `Papers.arxiv_2408_15648.schanuel_projCoeffSpace`: Schanuel asymptotic for `# ℙ^{2d+1}(ℚ, x)`.
* `Papers.arxiv_2408_15648.schwartz_zippel_exists_pos`: Schwartz–Zippel zero bound on finite
  Cartesian products over integral domains.
* `Papers.arxiv_2408_15648.ratMapLocus_ballCount_asymp`,
  `Papers.arxiv_2408_15648.tendsto_ratMapLocus_div_projSpaceBallCount`: asymptotic formula for
  `# ℛ^{(d)}(x)` and limit `# ℛ^{(d)}(x) / # ℙ^{2d+1}(ℚ, x) → 1`.

## Source correspondence

* `arXiv:2408.15648v3`, Section 2.1 (`v5_Submitted.tex:349-400`): height balls,
  Schanuel's theorem over `ℚ`, Schwartz–Zippel lemma, and height count of `ℛ^{(d)}(x)`.
* `arXiv:2408.15648v3`, Section 2.2 (`v5_Submitted.tex:420-429`):
  integer and projective box slices.

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open Filter Height
open scoped Topology ArithmeticFunction.Moebius LSeries.notation

/-! ### 1. Height balls, integer boxes, and primitive/coprime liftings -/

/-- Subset `S(x)` of integer tuples in `S ⊆ ℤ^N` with `max_i |C_i| ≤ x`
(`v5_Submitted.tex:350-351`). -/
def intBall {N : ℕ} (S : Set (Fin N → ℤ)) (x : ℝ) : Set (Fin N → ℤ) :=
  {C ∈ S | ∀ i : Fin N, |(C i : ℝ)| ≤ x}

theorem intBall_def {N : ℕ} (S : Set (Fin N → ℤ)) (x : ℝ) :
    intBall S x = {C ∈ S | ∀ i : Fin N, |(C i : ℝ)| ≤ x} :=
  rfl

@[simp]
theorem mem_intBall_iff {N : ℕ} {S : Set (Fin N → ℤ)} {x : ℝ} {C : Fin N → ℤ} :
    C ∈ intBall S x ↔ C ∈ S ∧ ∀ i : Fin N, |(C i : ℝ)| ≤ x :=
  Iff.rfl

/-- Subset `𝒮(x)` of rational projective points in `𝒮 ⊆ ℙ^m(ℚ)` with multiplicative Weil height at
most `x` (`v5_Submitted.tex:352-355`). -/
def projBall {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) (x : ℝ) : Set (ProjSpaceQ m) :=
  {P ∈ 𝒮 | P.mulHeight ≤ x}

theorem projBall_def {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) (x : ℝ) :
    projBall 𝒮 x = {P ∈ 𝒮 | P.mulHeight ≤ x} :=
  rfl

@[simp]
theorem mem_projBall_iff {m : ℕ} {𝒮 : Set (ProjSpaceQ m)} {x : ℝ} {P : ProjSpaceQ m} :
    P ∈ projBall 𝒮 x ↔ P ∈ 𝒮 ∧ P.mulHeight ≤ x :=
  Iff.rfl

/-- Axis-aligned integer box `Box(r⃗) = {C ∈ ℤ^N | ∀ i, |C_i| ≤ r_i}`
(`v5_Submitted.tex:420-421`). -/
def intBox {N : ℕ} (r : Fin N → ℝ) : Set (Fin N → ℤ) :=
  {C : Fin N → ℤ | ∀ i : Fin N, |(C i : ℝ)| ≤ r i}

theorem intBox_def {N : ℕ} (r : Fin N → ℝ) :
    intBox r = {C : Fin N → ℤ | ∀ i : Fin N, |(C i : ℝ)| ≤ r i} :=
  rfl

@[simp]
theorem mem_intBox_iff {N : ℕ} {r : Fin N → ℝ} {C : Fin N → ℤ} :
    C ∈ intBox r ↔ ∀ i : Fin N, |(C i : ℝ)| ≤ r i :=
  Iff.rfl

/-- Slice `S(r⃗) = S ∩ Box(r⃗)` of `S ⊆ ℤ^N` inside an axis-aligned box
(`v5_Submitted.tex:423-424`). -/
def intBoxSlice {N : ℕ} (S : Set (Fin N → ℤ)) (r : Fin N → ℝ) : Set (Fin N → ℤ) :=
  {C ∈ S | ∀ i : Fin N, |(C i : ℝ)| ≤ r i}

theorem intBoxSlice_def {N : ℕ} (S : Set (Fin N → ℤ)) (r : Fin N → ℝ) :
    intBoxSlice S r = {C ∈ S | ∀ i : Fin N, |(C i : ℝ)| ≤ r i} :=
  rfl

@[simp]
theorem mem_intBoxSlice_iff {N : ℕ} {S : Set (Fin N → ℤ)} {r : Fin N → ℝ} {C : Fin N → ℤ} :
    C ∈ intBoxSlice S r ↔ C ∈ S ∧ ∀ i : Fin N, |(C i : ℝ)| ≤ r i :=
  Iff.rfl

/-- Slice `𝒮(r⃗)` of `𝒮 ⊆ ℙ^m(ℚ)` whose normalized primitive integer coordinates satisfy
`|C_i| ≤ r_i` (`v5_Submitted.tex:425-428`). -/
def projBoxSlice {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) (r : Fin (m + 1) → ℝ) : Set (ProjSpaceQ m) :=
  {P ∈ 𝒮 | ∀ i : Fin (m + 1), |((projToPrimTuple P).1 i : ℝ)| ≤ r i}

theorem projBoxSlice_def {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) (r : Fin (m + 1) → ℝ) :
    projBoxSlice 𝒮 r = {P ∈ 𝒮 | ∀ i : Fin (m + 1), |((projToPrimTuple P).1 i : ℝ)| ≤ r i} :=
  rfl

@[simp]
theorem mem_projBoxSlice_iff {m : ℕ} {𝒮 : Set (ProjSpaceQ m)} {r : Fin (m + 1) → ℝ}
    {P : ProjSpaceQ m} :
    P ∈ projBoxSlice 𝒮 r ↔ P ∈ 𝒮 ∧ ∀ i : Fin (m + 1), |((projToPrimTuple P).1 i : ℝ)| ≤ r i :=
  Iff.rfl

/-- Normalized primitive integer representatives in `ℤ^{m+1}` of points in `𝒮 ⊆ ℙ^m(ℚ)`. -/
def normPrimLift {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) : Set (Fin (m + 1) → ℤ) :=
  {Q | ∃ hQ : IsNormalizedPrimTuple Q, primTupleToProj ⟨Q, hQ⟩ ∈ 𝒮}

theorem normPrimLift_def {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) :
    normPrimLift 𝒮 = {Q | ∃ hQ : IsNormalizedPrimTuple Q, primTupleToProj ⟨Q, hQ⟩ ∈ 𝒮} :=
  rfl

@[simp]
theorem mem_normPrimLift_iff {m : ℕ} {𝒮 : Set (ProjSpaceQ m)} {Q : Fin (m + 1) → ℤ} :
    Q ∈ normPrimLift 𝒮 ↔ ∃ hQ : IsNormalizedPrimTuple Q, primTupleToProj ⟨Q, hQ⟩ ∈ 𝒮 :=
  Iff.rfl

/-- Coprime integer tuples in `ℤ^{m+1}` spanning a rational projective point in `𝒮 ⊆ ℙ^m(ℚ)`. -/
def coprimeLift {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) : Set (Fin (m + 1) → ℤ) :=
  {Q | ∃ hgcd : Finset.univ.gcd Q = 1,
    Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q)
      (intCast_comp_ne_zero (ne_zero_of_gcd_eq_one hgcd)) ∈ 𝒮}

theorem coprimeLift_def {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) :
    coprimeLift 𝒮 = {Q | ∃ hgcd : Finset.univ.gcd Q = 1,
      Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q)
        (intCast_comp_ne_zero (ne_zero_of_gcd_eq_one hgcd)) ∈ 𝒮} :=
  rfl

@[simp]
theorem mem_coprimeLift_iff {m : ℕ} {𝒮 : Set (ProjSpaceQ m)} {Q : Fin (m + 1) → ℤ} :
    Q ∈ coprimeLift 𝒮 ↔ ∃ hgcd : Finset.univ.gcd Q = 1,
      Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q)
        (intCast_comp_ne_zero (ne_zero_of_gcd_eq_one hgcd)) ∈ 𝒮 :=
  Iff.rfl

/-- Every axis-aligned integer box `intBox r` in `ℤ^N` is finite. -/
theorem finite_intBox {N : ℕ} (r : Fin N → ℝ) : (intBox r).Finite := by
  let B : Fin N → ℤ := fun i ↦ max 0 ⌈r i⌉
  refine (Set.Finite.pi fun i ↦ Set.finite_Icc (-B i) (B i)).subset fun C hC i _ ↦ ?_
  have hi : |(C i : ℝ)| ≤ (B i : ℝ) := (hC i).trans ((Int.le_ceil (r i)).trans (by simp [B]))
  exact ⟨by exact_mod_cast (abs_le.mp hi).1, by exact_mod_cast (abs_le.mp hi).2⟩

/-- Every slice `intBoxSlice S r` is finite. -/
theorem finite_intBoxSlice {N : ℕ} (S : Set (Fin N → ℤ)) (r : Fin N → ℝ) :
    (intBoxSlice S r).Finite :=
  (finite_intBox r).subset fun _ h ↦ h.2

/-- Every bounded integer ball `intBall S x` is finite. -/
theorem finite_intBall {N : ℕ} (S : Set (Fin N → ℤ)) (x : ℝ) : (intBall S x).Finite :=
  finite_intBoxSlice S (fun _ ↦ x)

/-- `projBall 𝒮 x` coincides with the uniform box slice `projBoxSlice 𝒮 (fun _ ↦ x)`. -/
theorem projBall_eq_projBoxSlice {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) (x : ℝ) :
    projBall 𝒮 x = projBoxSlice 𝒮 (fun _ ↦ x) := by
  ext P
  simp only [mem_projBall_iff, mem_projBoxSlice_iff, mulHeight_projToPrimTuple]
  exact and_congr_right fun _ ↦ ciSup_le_iff (Finite.bddAbove_range _)

private noncomputable def normPrimBoxEquivProjBox {m : ℕ} (𝒮 : Set (ProjSpaceQ m))
    (r : Fin (m + 1) → ℝ) : intBoxSlice (normPrimLift 𝒮) r ≃ projBoxSlice 𝒮 r where
  toFun Q := ⟨primTupleToProj ⟨Q.1, Q.2.1.choose⟩, Q.2.1.choose_spec, by
    intro i
    have h := (primTupleEquivProj m).left_inv ⟨Q.1, Q.2.1.choose⟩
    have hi : (projToPrimTuple (primTupleToProj ⟨Q.1, Q.2.1.choose⟩)).1 i = Q.1 i :=
      congr_fun (congr_arg Subtype.val h) i
    simpa [hi] using Q.2.2 i⟩
  invFun P := ⟨(projToPrimTuple P.1).1,
    ⟨(projToPrimTuple P.1).2, by
      have hr := (primTupleEquivProj m).right_inv P.1
      change primTupleToProj (projToPrimTuple P.1) = P.1 at hr
      rw [hr]
      exact P.2.1⟩, P.2.2⟩
  left_inv Q := Subtype.ext <| funext fun i ↦
    congr_fun (congr_arg Subtype.val ((primTupleEquivProj m).left_inv ⟨Q.1, Q.2.1.choose⟩)) i
  right_inv P := Subtype.ext <| (primTupleEquivProj m).right_inv P.1

/-- Every projective box slice `projBoxSlice 𝒮 r` is finite. -/
theorem finite_projBoxSlice {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) (r : Fin (m + 1) → ℝ) :
    (projBoxSlice 𝒮 r).Finite := by
  have : Finite (intBoxSlice (normPrimLift 𝒮) r) := (finite_intBoxSlice _ r).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (normPrimBoxEquivProjBox 𝒮 r))

/-- Every projective height ball `projBall 𝒮 x` is finite. -/
theorem finite_projBall {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) (x : ℝ) : (projBall 𝒮 x).Finite := by
  rw [projBall_eq_projBoxSlice]
  exact finite_projBoxSlice 𝒮 _

/-- Number of integer tuples `# S(x)` in `intBall S x` (`v5_Submitted.tex:350-351`). -/
noncomputable def intBallCount {N : ℕ} (S : Set (Fin N → ℤ)) (x : ℝ) : ℕ :=
  Nat.card (intBall S x)

theorem intBallCount_def {N : ℕ} (S : Set (Fin N → ℤ)) (x : ℝ) :
    intBallCount S x = Nat.card (intBall S x) :=
  rfl

/-- Number of projective points `# 𝒮(x)` in `projBall 𝒮 x` (`v5_Submitted.tex:352-353`). -/
noncomputable def projBallCount {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) (x : ℝ) : ℕ :=
  Nat.card (projBall 𝒮 x)

theorem projBallCount_def {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) (x : ℝ) :
    projBallCount 𝒮 x = Nat.card (projBall 𝒮 x) :=
  rfl

/-- Number of rational projective points `# ℙ^m(ℚ, x)` of height at most `x`
(`v5_Submitted.tex:354-355`). -/
noncomputable def projSpaceBallCount (m : ℕ) (x : ℝ) : ℕ :=
  projBallCount (Set.univ : Set (ProjSpaceQ m)) x

theorem projSpaceBallCount_def (m : ℕ) (x : ℝ) :
    projSpaceBallCount m x = projBallCount (Set.univ : Set (ProjSpaceQ m)) x :=
  rfl

/-- Number of integer tuples `# Box(r⃗)` in `intBox r` (`v5_Submitted.tex:420-421`). -/
noncomputable def boxCount {N : ℕ} (r : Fin N → ℝ) : ℕ :=
  Nat.card (intBox r)

theorem boxCount_def {N : ℕ} (r : Fin N → ℝ) : boxCount r = Nat.card (intBox r) :=
  rfl

/-- Number of integer tuples `# S(r⃗)` in `intBoxSlice S r` (`v5_Submitted.tex:423-424`). -/
noncomputable def intBoxCount {N : ℕ} (S : Set (Fin N → ℤ)) (r : Fin N → ℝ) : ℕ :=
  Nat.card (intBoxSlice S r)

theorem intBoxCount_def {N : ℕ} (S : Set (Fin N → ℤ)) (r : Fin N → ℝ) :
    intBoxCount S r = Nat.card (intBoxSlice S r) :=
  rfl

/-- Number of projective points `# 𝒮(r⃗)` in `projBoxSlice 𝒮 r` (`v5_Submitted.tex:425-426`). -/
noncomputable def projBoxCount {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) (r : Fin (m + 1) → ℝ) : ℕ :=
  Nat.card (projBoxSlice 𝒮 r)

theorem projBoxCount_def {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) (r : Fin (m + 1) → ℝ) :
    projBoxCount 𝒮 r = Nat.card (projBoxSlice 𝒮 r) :=
  rfl

/-- Number of projective points `# ℙ^m(ℚ, r⃗)` in `projBoxSlice Set.univ r`
(`v5_Submitted.tex:427-428`). -/
noncomputable def projSpaceBoxCount (m : ℕ) (r : Fin (m + 1) → ℝ) : ℕ :=
  projBoxCount (Set.univ : Set (ProjSpaceQ m)) r

theorem projSpaceBoxCount_def (m : ℕ) (r : Fin (m + 1) → ℝ) :
    projSpaceBoxCount m r = projBoxCount (Set.univ : Set (ProjSpaceQ m)) r :=
  rfl

@[simp]
theorem intBoxCount_const {N : ℕ} (S : Set (Fin N → ℤ)) (x : ℝ) :
    intBoxCount S (fun _ ↦ x) = intBallCount S x :=
  rfl

@[simp]
theorem projBoxCount_const {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) (x : ℝ) :
    projBoxCount 𝒮 (fun _ ↦ x) = projBallCount 𝒮 x := by
  rw [projBoxCount_def, projBallCount_def, projBall_eq_projBoxSlice]

@[simp]
theorem projSpaceBoxCount_const (m : ℕ) (x : ℝ) :
    projSpaceBoxCount m (fun _ ↦ x) = projSpaceBallCount m x :=
  projBoxCount_const Set.univ x

/-- `projBoxCount 𝒮 r` agrees with `intBoxCount (normPrimLift 𝒮) r`. -/
theorem projBoxCount_eq_intBoxCount_normPrimLift {m : ℕ} (𝒮 : Set (ProjSpaceQ m))
    (r : Fin (m + 1) → ℝ) : projBoxCount 𝒮 r = intBoxCount (normPrimLift 𝒮) r :=
  (Nat.card_congr (normPrimBoxEquivProjBox 𝒮 r)).symm

private lemma mk_neg_eq_mk {m : ℕ} {Q : Fin (m + 1) → ℤ} (hQ : Q ≠ 0) :
    Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ (-Q)) (intCast_comp_ne_zero (neg_ne_zero.mpr hQ)) =
      Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q) (intCast_comp_ne_zero hQ) := by
  rw [Projectivization.mk_eq_mk_iff ℚ]
  exact ⟨-1, by ext i; simp⟩

/-- Each projective point in `projBoxSlice 𝒮 r` lifts to the two sign-opposite coprime integer
tuples `±Q` in `intBoxSlice (coprimeLift 𝒮) r` (`v5_Submitted.tex:344, 515-519`). -/
theorem two_mul_projBoxCount_eq_intBoxCount_coprimeLift {m : ℕ} (𝒮 : Set (ProjSpaceQ m))
    (r : Fin (m + 1) → ℝ) :
    2 * projBoxCount 𝒮 r = intBoxCount (coprimeLift 𝒮) r := by
  classical
  rw [projBoxCount_eq_intBoxCount_normPrimLift, intBoxCount_def, intBoxCount_def]
  let e : Bool × intBoxSlice (normPrimLift 𝒮) r ≃ intBoxSlice (coprimeLift 𝒮) r :=
    { toFun := fun
        | ⟨true, Q⟩ => ⟨Q.1, ⟨Q.2.1.1.2, by
            have hmem := Q.2.1.2
            rwa [primTupleToProj_def] at hmem⟩, Q.2.2⟩
        | ⟨false, Q⟩ => ⟨-Q.1, by
            rcases Q.2 with ⟨⟨hQ, hmem⟩, hbox⟩
            rw [primTupleToProj_def] at hmem
            simp only [mem_intBoxSlice_iff, mem_coprimeLift_iff]
            refine ⟨⟨hQ.gcd_neg, ?_⟩, fun i ↦ by simpa using hbox i⟩
            rwa [mk_neg_eq_mk hQ.ne_zero]⟩
      invFun := fun Q ↦
        if h : IsNormalizedPrimTuple Q.1 then
          ⟨true, ⟨Q.1, ⟨h, by rw [primTupleToProj_def]; exact Q.2.1.choose_spec⟩, Q.2.2⟩⟩
        else
          have hn : IsNormalizedPrimTuple (-Q.1) := by
            rcases isNormalizedPrimTuple_xor_neg Q.2.1.choose with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (h h1).elim
            · exact h2
          ⟨false, ⟨-Q.1, ⟨hn, by
            rw [primTupleToProj_def, mk_neg_eq_mk (ne_zero_of_gcd_eq_one Q.2.1.choose)]
            exact Q.2.1.choose_spec⟩, fun i ↦ by simpa using Q.2.2 i⟩⟩
      left_inv := fun ⟨b, Q⟩ ↦ by
        rcases Q.2 with ⟨⟨hQ, _⟩, _⟩
        cases b
        · have hnot : ¬ IsNormalizedPrimTuple (-Q.1) := fun hn ↦ hQ.1.not_neg hn.1
          dsimp only
          simp only [hnot, ↓reduceDIte, neg_neg, Subtype.coe_eta]
        · dsimp only
          simp only [hQ, ↓reduceDIte]
      right_inv := fun Q ↦ by
        apply Subtype.ext
        dsimp only
        by_cases h : IsNormalizedPrimTuple Q.1
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte, neg_neg] }
  have hcard := Nat.card_congr e
  have hbool : Nat.card Bool = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  simpa [Nat.card_prod, hbool] using hcard

/-- Twice `projBallCount 𝒮 x` equals the count of coprime integer lifts in `[-x, x]^{m+1}`. -/
theorem two_mul_projBallCount_eq_intBallCount_coprimeLift {m : ℕ} (𝒮 : Set (ProjSpaceQ m))
    (x : ℝ) : 2 * projBallCount 𝒮 x = intBallCount (coprimeLift 𝒮) x := by
  simpa using two_mul_projBoxCount_eq_intBoxCount_coprimeLift 𝒮 (fun _ ↦ x)

/-- Twice `# ℙ^m(ℚ, r⃗)` equals the count of coprime integer tuples in `Box(r⃗)`. -/
theorem two_mul_projSpaceBoxCount_eq (m : ℕ) (r : Fin (m + 1) → ℝ) :
    2 * projSpaceBoxCount m r =
      intBoxCount {Q : Fin (m + 1) → ℤ | Finset.univ.gcd Q = 1} r := by
  have huniv : coprimeLift (Set.univ : Set (ProjSpaceQ m)) =
      {Q : Fin (m + 1) → ℤ | Finset.univ.gcd Q = 1} := by
    ext Q; simp
  simpa [projSpaceBoxCount_def, huniv] using
    two_mul_projBoxCount_eq_intBoxCount_coprimeLift (Set.univ : Set (ProjSpaceQ m)) r

/-- Twice `# ℙ^m(ℚ, x)` equals the count of coprime integer tuples in `[-x, x]^{m+1}`. -/
theorem two_mul_projSpaceBallCount_eq (m : ℕ) (x : ℝ) :
    2 * projSpaceBallCount m x =
      intBallCount {Q : Fin (m + 1) → ℤ | Finset.univ.gcd Q = 1} x := by
  simpa using two_mul_projSpaceBoxCount_eq m (fun _ ↦ x)

/-! ### 2. Cardinality of integer boxes and Schanuel's theorem over `ℚ` -/

/-- Membership criterion `|(z : ℝ)| ≤ x ↔ z ∈ [-⌊x⌋₊, ⌊x⌋₊]` for `x ≥ 0`. -/
theorem abs_intCast_le_iff_mem_Icc {z : ℤ} {x : ℝ} (hx : 0 ≤ x) :
    |(z : ℝ)| ≤ x ↔ z ∈ Finset.Icc (-(⌊x⌋₊ : ℤ)) (⌊x⌋₊ : ℤ) := by
  rw [Finset.mem_Icc, ← abs_le]
  have hcast : |(z : ℝ)| = ((z.natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have h1 : |(z : ℝ)| ≤ x ↔ z.natAbs ≤ ⌊x⌋₊ := by
    rw [hcast, Nat.le_floor_iff hx]
  have h2 : |z| ≤ (⌊x⌋₊ : ℤ) ↔ z.natAbs ≤ ⌊x⌋₊ := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le
  exact h1.trans h2.symm

/-- For nonnegative side lengths `r_i ≥ 0`, `boxCount r = ∏ i, (2 * ⌊r_i⌋₊ + 1)`. -/
theorem boxCount_eq_prod {N : ℕ} {r : Fin N → ℝ} (hr : ∀ i : Fin N, 0 ≤ r i) :
    boxCount r = ∏ i : Fin N, (2 * ⌊r i⌋₊ + 1) := by
  let S : Finset (Fin N → ℤ) :=
    Fintype.piFinset fun i : Fin N ↦ Finset.Icc (-(⌊r i⌋₊ : ℤ)) (⌊r i⌋₊ : ℤ)
  have hset : intBox r = (S : Set (Fin N → ℤ)) := by
    ext C
    simp only [mem_intBox_iff, Finset.mem_coe, S, Fintype.mem_piFinset]
    exact forall_congr' fun i ↦ abs_intCast_le_iff_mem_Icc (hr i)
  rw [boxCount_def, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc]
  omega

private lemma coprime_ballCount_eq_floor {N : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    intBallCount {Q : Fin N → ℤ | Finset.univ.gcd Q = 1} x =
      intBallCount {Q : Fin N → ℤ | Finset.univ.gcd Q = 1} (⌊x⌋₊ : ℝ) := by
  have hset : intBall {Q : Fin N → ℤ | Finset.univ.gcd Q = 1} x =
      intBall {Q : Fin N → ℤ | Finset.univ.gcd Q = 1} (⌊x⌋₊ : ℝ) := by
    ext Q
    simp only [mem_intBall_iff, abs_intCast_le_iff_mem_Icc hx,
      abs_intCast_le_iff_mem_Icc (Nat.cast_nonneg ⌊x⌋₊), Nat.floor_natCast]
  rw [intBallCount_def, intBallCount_def, hset]

private lemma nonzero_intBall_decomp {N B : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B) :
    (2 * B + 1) ^ N - 1 =
      ∑ g ∈ Finset.Icc 1 B,
        intBallCount {Q : Fin N → ℤ | Finset.univ.gcd Q = 1} ((B / g : ℕ) : ℝ) := by
  classical
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let I : ℕ → Finset ℤ := fun M ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let AllNZ : Finset (Fin N → ℤ) := (Fintype.piFinset fun _ : Fin N ↦ I B).erase 0
  let Prim : ℕ → Finset (Fin N → ℤ) := fun M ↦
    (Fintype.piFinset fun _ : Fin N ↦ I M).filter fun Q ↦ Finset.univ.gcd Q = 1
  have hIB : (I B).card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  have hAll_card : AllNZ.card = (2 * B + 1) ^ N - 1 := by
    have h0 : (0 : Fin N → ℤ) ∈ Fintype.piFinset fun _ : Fin N ↦ I B := by simp [I]
    rw [Finset.card_erase_of_mem h0, Fintype.card_piFinset]
    simp [hIB]
  have hPrim_card : ∀ M : ℕ, (Prim M).card =
      intBallCount {Q : Fin N → ℤ | Finset.univ.gcd Q = 1} (M : ℝ) := by
    intro M
    have hset : intBall {Q : Fin N → ℤ | Finset.univ.gcd Q = 1} (M : ℝ) =
        (Prim M : Set (Fin N → ℤ)) := by
      ext Q
      simp only [mem_intBall_iff, Set.mem_ofPred, Finset.mem_coe, Prim, Finset.mem_filter,
        Fintype.mem_piFinset, abs_intCast_le_iff_mem_Icc (Nat.cast_nonneg M),
        Nat.floor_natCast, I]
      exact and_comm
    rw [intBallCount_def, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [← hAll_card]
  simp_rw [← hPrim_card]
  have hsigma : ∑ g ∈ Finset.Icc 1 B, (Prim (B / g)).card =
      ((Finset.Icc 1 B).sigma fun g ↦ Prim (B / g)).card :=
    (Finset.card_sigma _ _).symm
  rw [hsigma]
  symm
  refine Finset.card_bij (fun p _ ↦ (p.1 : ℤ) • p.2) ?_ ?_ ?_
  · rintro ⟨g, Q⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Prim, Finset.mem_filter,
      Fintype.mem_piFinset, I] at hp
    rcases hp with ⟨⟨hg1, _⟩, hQI, hQgcd⟩
    rw [Finset.mem_erase, Fintype.mem_piFinset]
    refine ⟨?_, fun i ↦ ?_⟩
    · intro h0
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (ne_zero_of_gcd_eq_one hQgcd)
      simp only [Pi.zero_apply] at hi₀
      have hgi := congr_fun h0 i₀
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, Int.natCast_eq_zero] at hgi
      rcases hgi with hg0 | hQi0
      · omega
      · exact hi₀ hQi0
    · have hi := hQI i
      have hmul : (g : ℤ) * ((B / g : ℕ) : ℤ) ≤ (B : ℤ) := by exact_mod_cast Nat.mul_div_le B g
      rw [Finset.mem_Icc, Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨g₁, Q₁⟩ hp₁ ⟨g₂, Q₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Prim, Finset.mem_filter] at hp₁ hp₂
    have hgcd_smul : ∀ (g : ℕ) (Q : Fin N → ℤ), Finset.univ.gcd Q = 1 →
        Finset.univ.gcd ((g : ℤ) • Q) = (g : ℤ) := by
      intro g Q hQ
      change Finset.univ.gcd (fun i ↦ (g : ℤ) * Q i) = (g : ℤ)
      rw [Finset.gcd_mul_left, hQ, mul_one, Int.normalize_of_nonneg (by positivity)]
    have hg_eq : (g₁ : ℤ) = (g₂ : ℤ) := by
      rw [← hgcd_smul g₁ Q₁ hp₁.2.2, ← hgcd_smul g₂ Q₂ hp₂.2.2, heq]
    have hg_nat : g₁ = g₂ := Int.ofNat.inj hg_eq
    subst hg_nat
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext i
    have hi := congr_fun heq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ (by have := hp₁.1.1; positivity : (g₁ : ℤ) ≠ 0) hi
  · intro C hC
    simp only [AllNZ, Finset.mem_erase, Fintype.mem_piFinset, I, Finset.mem_Icc] at hC
    rcases hC with ⟨hC0, hCB⟩
    obtain ⟨Q, hCQ, hQgcd⟩ := Finset.univ.extract_gcd C Finset.univ_nonempty
    let d : ℤ := Finset.univ.gcd C
    have hd_nonneg : 0 ≤ d := by
      by_contra hneg
      push Not at hneg
      have hd_norm : normalize d = d := Finset.normalize_gcd
      rw [Int.normalize_of_nonpos hneg.le] at hd_norm
      omega
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hC0
    simp only [Pi.zero_apply] at hi₀
    have hd_ne : d ≠ 0 := fun hd0 ↦ hi₀ (Finset.gcd_eq_zero_iff.mp hd0 i₀ (Finset.mem_univ i₀))
    let g : ℕ := d.natAbs
    have hg_cast : (g : ℤ) = d := Int.natAbs_of_nonneg hd_nonneg
    have hg_pos : 1 ≤ g := by
      have : 0 < d := lt_of_le_of_ne hd_nonneg hd_ne.symm
      omega
    have hd_dvd : d ∣ C i₀ := Finset.gcd_dvd (Finset.mem_univ i₀)
    have hg_le_B : g ≤ B := by
      have h1 : g ≤ (C i₀).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hi₀) (Int.natAbs_dvd_natAbs.mpr hd_dvd)
      have h2 : ((C i₀).natAbs : ℤ) ≤ (B : ℤ) := by
        simpa [Int.natCast_natAbs] using abs_le.mpr (hCB i₀)
      omega
    refine ⟨⟨g, Q⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Prim, Finset.mem_filter,
        Fintype.mem_piFinset, I]
      refine ⟨⟨hg_pos, hg_le_B⟩, fun i ↦ ?_, hQgcd⟩
      have hi_eq : C i = (g : ℤ) * Q i := by rw [hg_cast]; exact hCQ i (Finset.mem_univ i)
      have hQi_abs : (g : ℤ) * |Q i| ≤ (B : ℤ) := by
        calc (g : ℤ) * |Q i| = |C i| := by
              symm
              rw [hi_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg g)]
          _ ≤ (B : ℤ) := abs_le.mpr (hCB i)
      have hQi_nat : (Q i).natAbs ≤ B / g := by
        rw [Nat.le_div_iff_mul_le hg_pos]
        have : ((Q i).natAbs * g : ℤ) ≤ (B : ℤ) := by
          rw [mul_comm]
          simpa [Int.natCast_natAbs] using hQi_abs
        exact_mod_cast this
      have hQi_int : |Q i| ≤ ((B / g : ℕ) : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hQi_nat
      exact abs_le.mp hQi_int
    · ext i
      simp only [Pi.smul_apply, smul_eq_mul, hg_cast]
      exact (hCQ i (Finset.mem_univ i)).symm

private lemma coprime_ballCount_eq_sum_moebius {N B : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B) :
    (intBallCount {Q : Fin N → ℤ | Finset.univ.gcd Q = 1} (B : ℝ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 B,
        (ArithmeticFunction.moebius k : ℝ) * ((2 * ((B / k : ℕ) : ℝ) + 1) ^ N - 1) := by
  let F : ℕ → ℝ := fun n ↦ (intBallCount {Q : Fin N → ℤ | Finset.univ.gcd Q = 1} (n : ℝ) : ℝ)
  let G : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + 1) ^ N - 1
  have hFG : ∀ n : ℕ, 1 ≤ n → G n = ∑ d ∈ Finset.Icc 1 n, F (n / d) := by
    intro n hn
    have hnat := nonzero_intBall_decomp hN hn
    have h1 : (1 : ℕ) ≤ (2 * n + 1) ^ N := Nat.one_le_pow N (2 * n + 1) (by omega)
    have hcast : (((2 * n + 1) ^ N - 1 : ℕ) : ℝ) = ∑ d ∈ Finset.Icc 1 n, F (n / d) := by
      dsimp only [F]
      exact_mod_cast hnat
    rwa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] at hcast
  exact ArithmeticFunction.sum_Icc_div_eq_iff_moebius_mul.mp hFG B hB

/-- Telescoping tail bound `∑' k : ℕ, 1 / (k + B + 1)^N ≤ 1 / B` for `N ≥ 2` and `B ≥ 1`. -/
theorem tsum_inv_pow_tail_le {N B : ℕ} (hN : 2 ≤ N) (hB : 1 ≤ B) :
    (∑' k : ℕ, 1 / ((k + B + 1 : ℕ) : ℝ) ^ N) ≤ 1 / (B : ℝ) := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun K ↦ ?_
  calc ∑ k ∈ Finset.range K, 1 / ((k + B + 1 : ℕ) : ℝ) ^ N
      ≤ ∑ k ∈ Finset.range K, (1 / ((k + B : ℕ) : ℝ) - 1 / ((k + 1 + B : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hm1 : (1 : ℝ) ≤ ((k + B : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + B)
        have hpos1 : (0 : ℝ) < ((k + B : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hm1
        have hpos2 : (0 : ℝ) < ((k + B + 1 : ℕ) : ℝ) := by positivity
        have hsub : 1 / ((k + B : ℕ) : ℝ) - 1 / ((k + 1 + B : ℕ) : ℝ) =
            1 / (((k + B : ℕ) : ℝ) * ((k + B + 1 : ℕ) : ℝ)) := by
          have heq : ((k + 1 + B : ℕ) : ℝ) = ((k + B : ℕ) : ℝ) + 1 := by push_cast; ring
          have heq' : ((k + B + 1 : ℕ) : ℝ) = ((k + B : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [heq, heq']
          field_simp
          ring
        rw [hsub]
        refine one_div_le_one_div_of_le (mul_pos hpos1 hpos2) ?_
        calc ((k + B : ℕ) : ℝ) * ((k + B + 1 : ℕ) : ℝ)
            ≤ ((k + B + 1 : ℕ) : ℝ) ^ 2 := by
              have hle : ((k + B : ℕ) : ℝ) ≤ ((k + B + 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_succ _
              nlinarith
          _ ≤ ((k + B + 1 : ℕ) : ℝ) ^ N :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k + B + 1)) hN
    _ = 1 / (B : ℝ) - 1 / ((K + B : ℕ) : ℝ) := by
        simpa [zero_add] using
          (Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k + B : ℕ) : ℝ)) K)
    _ ≤ 1 / (B : ℝ) := sub_le_self _ (by positivity)

private lemma abs_moebius_div_pow_le {N : ℕ} (k : ℕ) :
    |(ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ N| ≤ 1 / (k : ℝ) ^ N := by
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ N)]
  have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
  exact div_le_div_of_nonneg_right hmu (by positivity)

private lemma summable_moebius_div_pow {N : ℕ} (hN : 2 ≤ N) :
    Summable (fun k : ℕ ↦ (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ N) := by
  refine (Real.summable_one_div_nat_pow.mpr (by omega : 1 < N)).of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_moebius_div_pow_le k

private lemma tsum_moebius_div_pow {N : ℕ} (hN : 2 ≤ N) :
    (∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ N) =
      1 / (riemannZeta (N : ℂ)).re := by
  have hs : 1 < ((N : ℂ)).re := by simp; omega
  have hmul := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hmul
  have h1lt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hzeta_im : (riemannZeta (N : ℂ)).im = 0 := by
    simpa using riemannZeta_im_eq_zero_of_one_lt h1lt
  have hzeta_eq : riemannZeta (N : ℂ) = ((riemannZeta (N : ℂ)).re : ℂ) :=
    Complex.ext rfl hzeta_im
  have hL_eq : L ↗μ (N : ℂ) =
      (((∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ N) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, LSeries]
    refine tsum_congr fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [LSeries.term_of_ne_zero hk, Complex.cpow_natCast]
  rw [hzeta_eq, hL_eq, ← Complex.ofReal_mul] at hmul
  have hmul_real : (riemannZeta (N : ℂ)).re *
      (∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ N) = 1 :=
    Complex.ofReal_injective (by simpa using hmul)
  exact eq_one_div_of_mul_eq_one_right hmul_real

private lemma floor_odd_pow_approx {N : ℕ} {y : ℝ} (hy : 1 ≤ y) :
    |(2 * (⌊y⌋₊ : ℝ) + 1) ^ N - 1 - (2 * y) ^ N| ≤
      ((N : ℝ) * 3 ^ (N - 1) + 1) * y ^ (N - 1) := by
  let u : ℝ := 2 * (⌊y⌋₊ : ℝ) + 1
  let v : ℝ := 2 * y
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hfl_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hfl_gt : y - 1 < (⌊y⌋₊ : ℝ) := Nat.sub_one_lt_floor y
  have huv_abs : |u - v| ≤ 1 := abs_le.mpr ⟨by dsimp [u, v]; linarith, by dsimp [u, v]; linarith⟩
  have hu_le : |u| ≤ 3 * y := by
    rw [abs_of_nonneg (by dsimp [u]; positivity)]
    dsimp [u]; linarith
  have hv_le : |v| ≤ 3 * y := by
    rw [abs_of_nonneg (by dsimp [v]; positivity)]
    dsimp [v]; linarith
  have hdiff : |u ^ N - v ^ N| ≤ (N : ℝ) * (3 * y) ^ (N - 1) := by
    rw [← geom_sum₂_mul u v N, abs_mul]
    calc |∑ i ∈ Finset.range N, u ^ i * v ^ (N - 1 - i)| * |u - v|
        ≤ |∑ i ∈ Finset.range N, u ^ i * v ^ (N - 1 - i)| * 1 :=
          mul_le_mul_of_nonneg_left huv_abs (abs_nonneg _)
      _ = |∑ i ∈ Finset.range N, u ^ i * v ^ (N - 1 - i)| := mul_one _
      _ ≤ ∑ i ∈ Finset.range N, |u ^ i * v ^ (N - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range N, (3 * y) ^ (N - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [abs_mul, abs_pow, abs_pow]
          calc |u| ^ i * |v| ^ (N - 1 - i)
              ≤ (3 * y) ^ i * (3 * y) ^ (N - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu_le i)
                  (pow_le_pow_left₀ (abs_nonneg _) hv_le _) (by positivity) (by positivity)
            _ = (3 * y) ^ (N - 1) := by
                rw [← pow_add]
                congr 1
                omega
      _ = (N : ℝ) * (3 * y) ^ (N - 1) := by simp
  have hy_pow : 1 ≤ y ^ (N - 1) := one_le_pow₀ hy
  calc |u ^ N - 1 - v ^ N| = |(u ^ N - v ^ N) - 1| := by ring_nf
    _ ≤ |u ^ N - v ^ N| + |(-1 : ℝ)| := by
        simpa [sub_eq_add_neg] using abs_add_le (u ^ N - v ^ N) (-1 : ℝ)
    _ ≤ (N : ℝ) * (3 * y) ^ (N - 1) + 1 := by simpa using add_le_add_right hdiff 1
    _ ≤ (N : ℝ) * (3 * y) ^ (N - 1) + y ^ (N - 1) := by linarith
    _ = ((N : ℝ) * 3 ^ (N - 1) + 1) * y ^ (N - 1) := by rw [mul_pow]; ring

/-- Schanuel's theorem over `ℚ` for `ℙ^m(ℚ)` (`m ≥ 2`): `# ℙ^m(ℚ, x)` equals
`(1 / (2 ζ(m + 1))) (2x)^{m + 1} + O(x^m)`. -/
theorem schanuel_projSpaceQ_pow {m : ℕ} (hm : 2 ≤ m) :
    (fun x : ℝ ↦ (projSpaceBallCount m x : ℝ) -
        1 / (2 * (riemannZeta (m + 1 : ℕ)).re) * (2 * x) ^ (m + 1))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ m) := by
  let N : ℕ := m + 1
  let S_m : ℝ := ∑' k : ℕ, 1 / (k : ℝ) ^ m
  have hSm_sum : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ m) :=
    Real.summable_one_div_nat_pow.mpr (by omega : 1 < m)
  let C_tot : ℝ := (((N : ℝ) * 3 ^ m + 1) * S_m + 2 ^ (N + 1)) / 2
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_tot, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  let B : ℕ := ⌊x⌋₊
  have hB1 : 1 ≤ B := Nat.le_floor (by exact_mod_cast hx1)
  have hB_ge : x / 2 ≤ (B : ℝ) := by
    have := Nat.sub_one_lt_floor x
    linarith
  have hprim : 2 * (projSpaceBallCount m x : ℝ) =
      ∑ k ∈ Finset.Icc 1 B,
        (ArithmeticFunction.moebius k : ℝ) * ((2 * ((B / k : ℕ) : ℝ) + 1) ^ N - 1) := by
    have h2_cast : 2 * (projSpaceBallCount m x : ℝ) =
        (intBallCount {Q : Fin N → ℤ | Finset.univ.gcd Q = 1} x : ℝ) := by
      exact_mod_cast two_mul_projSpaceBallCount_eq m x
    rw [h2_cast, coprime_ballCount_eq_floor hx0,
      coprime_ballCount_eq_sum_moebius (by omega) hB1]
  have herr1 : |∑ k ∈ Finset.Icc 1 B,
        (ArithmeticFunction.moebius k : ℝ) * ((2 * ((B / k : ℕ) : ℝ) + 1) ^ N - 1) -
      (2 * x) ^ N * ∑ k ∈ Finset.Icc 1 B, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ N| ≤
        ((N : ℝ) * 3 ^ m + 1) * S_m * x ^ m := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Icc 1 B, ((ArithmeticFunction.moebius k : ℝ) *
            ((2 * ((B / k : ℕ) : ℝ) + 1) ^ N - 1) -
          (2 * x) ^ N * ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ N))|
        ≤ ∑ k ∈ Finset.Icc 1 B, |(ArithmeticFunction.moebius k : ℝ) *
            (((2 * ((B / k : ℕ) : ℝ) + 1) ^ N - 1) - (2 * (x / (k : ℝ))) ^ N)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          apply le_of_eq
          congr 1
          have hk0 : (k : ℝ) ≠ 0 := by
            have := (Finset.mem_Icc.mp hk).1
            positivity
          rw [mul_pow (2 : ℝ) (x / (k : ℝ)) N, div_pow, mul_pow (2 : ℝ) x N]
          field_simp [hk0]
      _ ≤ ∑ k ∈ Finset.Icc 1 B, ((N : ℝ) * 3 ^ m + 1) * (x / (k : ℝ)) ^ m := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hk_pos : 0 < k := hk.1
          have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
          have hy1 : 1 ≤ x / (k : ℝ) := (one_le_div hkR_pos).mpr
            ((Nat.cast_le.mpr hk.2).trans (Nat.floor_le hx0))
          have hfl_div : B / k = ⌊x / (k : ℝ)⌋₊ := by
            apply le_antisymm
            · refine Nat.le_floor ?_
              rw [le_div_iff₀ hkR_pos]
              calc ((B / k : ℕ) : ℝ) * (k : ℝ) = (((B / k) * k : ℕ) : ℝ) := by push_cast; rfl
                _ ≤ (B : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self B k)
                _ ≤ x := Nat.floor_le hx0
            · rw [Nat.le_div_iff_mul_le hk_pos]
              refine Nat.le_floor ?_
              calc ((⌊x / (k : ℝ)⌋₊ * k : ℕ) : ℝ)
                  = (⌊x / (k : ℝ)⌋₊ : ℝ) * (k : ℝ) := by push_cast; rfl
                _ ≤ (x / (k : ℝ)) * (k : ℝ) :=
                    mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hkR_pos.le
                _ = x := div_mul_cancel₀ x hkR_pos.ne'
          rw [abs_mul, hfl_div]
          have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
          have hap := floor_odd_pow_approx (N := N) hy1
          simpa [N] using mul_le_mul hmu hap (abs_nonneg _) zero_le_one
      _ = ((N : ℝ) * 3 ^ m + 1) * x ^ m * ∑ k ∈ Finset.Icc 1 B, 1 / (k : ℝ) ^ m := by
          have hterm : ∀ k : ℕ, ((N : ℝ) * 3 ^ m + 1) * (x / (k : ℝ)) ^ m =
              ((N : ℝ) * 3 ^ m + 1) * x ^ m * (1 / (k : ℝ) ^ m) := fun k ↦ by
            rw [div_pow]; ring
          simp_rw [hterm, ← Finset.mul_sum]
      _ ≤ ((N : ℝ) * 3 ^ m + 1) * x ^ m * S_m := by
          gcongr
          exact hSm_sum.sum_le_tsum (Finset.Icc 1 B) fun _ _ ↦ by positivity
      _ = ((N : ℝ) * 3 ^ m + 1) * S_m * x ^ m := by ring
  have herr2 : |(2 * x) ^ N * ∑ k ∈ Finset.Icc 1 B,
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ N -
      (2 * x) ^ N * (1 / (riemannZeta (N : ℂ)).re)| ≤ 2 ^ (N + 1) * x ^ m := by
    rw [← tsum_moebius_div_pow (by omega : 2 ≤ N), ← mul_sub]
    have hsum_mu := summable_moebius_div_pow (N := N) (by omega)
    have hIcc_range : ∑ k ∈ Finset.Icc 1 B, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ N =
        ∑ k ∈ Finset.range (B + 1), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ N := by
      have hsplit : Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) := by
        ext k; simp [Finset.mem_range, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp
    rw [hIcc_range, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * x) ^ N), abs_sub_comm,
      ← hsum_mu.sum_add_tsum_nat_add (B + 1), add_sub_cancel_left]
    have htail_abs : |∑' k : ℕ, (ArithmeticFunction.moebius (k + (B + 1)) : ℝ) /
          ((k + (B + 1) : ℕ) : ℝ) ^ N| ≤ 1 / (B : ℝ) := by
      have h1 := norm_tsum_le_tsum_norm (hsum_mu.comp_injective (add_left_injective (B + 1))).norm
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ((Summable.tsum_le_tsum (fun k ↦ ?_)
        (hsum_mu.comp_injective (add_left_injective (B + 1))).norm
        ((Real.summable_one_div_nat_pow.mpr (by omega : 1 < N)).comp_injective
          (add_left_injective (B + 1)))).trans ?_)
      · dsimp only [Function.comp_apply]
        rw [Real.norm_eq_abs]
        exact abs_moebius_div_pow_le (k + (B + 1))
      · simpa [add_assoc] using tsum_inv_pow_tail_le (N := N) (B := B) (by omega) hB1
    calc (2 * x) ^ N * |∑' k : ℕ, (ArithmeticFunction.moebius (k + (B + 1)) : ℝ) /
            ((k + (B + 1) : ℕ) : ℝ) ^ N|
        ≤ (2 * x) ^ N * (1 / (B : ℝ)) :=
          mul_le_mul_of_nonneg_left htail_abs (by positivity)
      _ ≤ (2 * x) ^ N * (1 / (x / 2)) := by gcongr
      _ = 2 ^ (N + 1) * x ^ m := by
          have hx_ne : x ≠ 0 := by positivity
          have hpow : x ^ N = x ^ m * x := by rw [← pow_succ]
          rw [mul_pow, hpow]
          field_simp [hx_ne]
          ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x ^ m)]
  have hmain : |2 * (projSpaceBallCount m x : ℝ) -
      (2 * x) ^ N * (1 / (riemannZeta (N : ℂ)).re)| ≤
      (((N : ℝ) * 3 ^ m + 1) * S_m + 2 ^ (N + 1)) * x ^ m := by
    rw [hprim]
    calc |∑ k ∈ Finset.Icc 1 B,
            (ArithmeticFunction.moebius k : ℝ) * ((2 * ((B / k : ℕ) : ℝ) + 1) ^ N - 1) -
          (2 * x) ^ N * (1 / (riemannZeta (N : ℂ)).re)|
        ≤ |∑ k ∈ Finset.Icc 1 B,
              (ArithmeticFunction.moebius k : ℝ) * ((2 * ((B / k : ℕ) : ℝ) + 1) ^ N - 1) -
            (2 * x) ^ N * ∑ k ∈ Finset.Icc 1 B,
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ N| +
          |(2 * x) ^ N * ∑ k ∈ Finset.Icc 1 B,
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ N -
            (2 * x) ^ N * (1 / (riemannZeta (N : ℂ)).re)| :=
          abs_sub_le _ _ _
      _ ≤ ((N : ℝ) * 3 ^ m + 1) * S_m * x ^ m + 2 ^ (N + 1) * x ^ m := add_le_add herr1 herr2
      _ = (((N : ℝ) * 3 ^ m + 1) * S_m + 2 ^ (N + 1)) * x ^ m := by ring
  have hdiv : |(projSpaceBallCount m x : ℝ) -
      1 / (2 * (riemannZeta (m + 1 : ℕ)).re) * (2 * x) ^ (m + 1)| =
      |2 * (projSpaceBallCount m x : ℝ) -
        (2 * x) ^ N * (1 / (riemannZeta (N : ℂ)).re)| / 2 := by
    have halg : (projSpaceBallCount m x : ℝ) -
        1 / (2 * (riemannZeta (m + 1 : ℕ)).re) * (2 * x) ^ (m + 1) =
        (2 * (projSpaceBallCount m x : ℝ) -
          (2 * x) ^ N * (1 / (riemannZeta (N : ℂ)).re)) / 2 := by
      dsimp [N]
      ring
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
    rw [halg, abs_div, h2]
  rw [hdiv]
  dsimp [C_tot]
  linarith

/-- Schanuel's asymptotic for `# ℙ^{2d+1}(ℚ, x)` (`v5_Submitted.tex:361-366`). -/
theorem schanuel_projCoeffSpace {d : ℕ} (hd : 2 ≤ d) :
    (fun x : ℝ ↦ (projSpaceBallCount (2 * d + 1) x : ℝ) -
        1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re) * (2 * x) ^ (2 * d + 2))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (2 * d + 1) * Real.log x) := by
  refine (schanuel_projSpaceQ_pow (m := 2 * d + 1) (by omega)).trans ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog : 1 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hx0 _),
    abs_of_pos (mul_pos (pow_pos hx0 _) (lt_of_lt_of_le zero_lt_one hlog)), one_mul]
  exact le_mul_of_one_le_right (by positivity) hlog

/-! ### 3. Schwartz–Zippel lemma and height-ball count for `ℛ^{(d)}` -/

/-- Schwartz–Zippel zero bound on finite Cartesian products over an integral domain
(`v5_Submitted.tex:373-381`). -/
theorem schwartz_zippel_exists_pos {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} (hn : 0 < n) (f : MvPolynomial (Fin n) R) (hf : f ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Fin n → Finset R, (∀ i : Fin n, (I i).Nonempty) →
      (((Fintype.piFinset I).filter (fun x ↦ MvPolynomial.eval x f = 0)).card : ℝ) ≤
        C * (∏ i : Fin n, ((I i).card : ℝ)) * ∑ i : Fin n, 1 / ((I i).card : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let C : ℝ := ∑ i : Fin n, ((f.degreeOf i + 1 : ℕ) : ℝ)
  have hC_pos : 0 < C := Finset.sum_pos (fun i _ ↦ by positivity) Finset.univ_nonempty
  refine ⟨C, hC_pos, fun I hI ↦ ?_⟩
  have hprod_pos : (0 : ℚ≥0) < ∏ i : Fin n, ((I i).card : ℚ≥0) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hI i).card_pos
  have hsz := (div_le_iff₀ hprod_pos).mp (MvPolynomial.schwartz_zippel_sum_degreeOf hf I)
  have hreal : (((Fintype.piFinset I).filter (fun x ↦ MvPolynomial.eval x f = 0)).card : ℝ) ≤
      (∑ i : Fin n, (f.degreeOf i : ℝ) / ((I i).card : ℝ)) *
        ∏ i : Fin n, ((I i).card : ℝ) := by
    have hreal_cast := (NNRat.cast_le (K := ℝ)).mpr hsz
    rw [NNRat.cast_natCast, NNRat.cast_mul, ← NNRat.coe_castHom, map_sum, map_prod] at hreal_cast
    simpa only [NNRat.coe_castHom, NNRat.cast_div, NNRat.cast_natCast] using hreal_cast
  refine hreal.trans ?_
  calc (∑ i : Fin n, (f.degreeOf i : ℝ) / ((I i).card : ℝ)) * ∏ i : Fin n, ((I i).card : ℝ)
      ≤ (∑ i : Fin n, C * (1 / ((I i).card : ℝ))) * ∏ i : Fin n, ((I i).card : ℝ) := by
        gcongr with i
        rw [mul_one_div]
        gcongr
        calc (f.degreeOf i : ℝ) ≤ ((f.degreeOf i + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_succ _
          _ ≤ C := Finset.single_le_sum (f := fun j : Fin n ↦ ((f.degreeOf j + 1 : ℕ) : ℝ))
              (fun _ _ ↦ by positivity) (Finset.mem_univ i)
    _ = C * (∏ i : Fin n, ((I i).card : ℝ)) * ∑ i : Fin n, 1 / ((I i).card : ℝ) := by
        rw [← Finset.mul_sum]; ring

/-- Bound on `# (ℙ^{2d+1}(ℚ, r⃗) \ ℛ^{(d)}(r⃗))` via Schwartz–Zippel applied to `genericResultant d`
(`v5_Submitted.tex:392-398, 540`). -/
theorem exists_pos_projBoxCount_compl_ratMapLocus_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : Fin (2 * d + 2) → ℝ, (∀ i, 0 ≤ r i) →
      (projBoxCount (ratMapLocus d)ᶜ r : ℝ) ≤
        C * (boxCount r : ℝ) * ∑ i : Fin (2 * d + 2), 1 / (2 * (⌊r i⌋₊ : ℝ) + 1) := by
  obtain ⟨C, hC, hsz⟩ := schwartz_zippel_exists_pos (by omega : 0 < 2 * d + 2)
    (genericResultant d) (genericResultant_ne_zero d)
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  classical
  let I : Fin (2 * d + 2) → Finset ℤ :=
    fun i ↦ Finset.Icc (-(⌊r i⌋₊ : ℤ)) (⌊r i⌋₊ : ℤ)
  have hI_nonempty : ∀ i, (I i).Nonempty := fun i ↦ ⟨0, by simp [I]⟩
  have hI_card : ∀ i, ((I i).card : ℝ) = 2 * (⌊r i⌋₊ : ℝ) + 1 := fun i ↦ by
    have h : (I i).card = 2 * ⌊r i⌋₊ + 1 := by
      simp only [I, Int.card_Icc]
      omega
    exact_mod_cast h
  let Z : Finset (Fin (2 * d + 2) → ℤ) :=
    (Fintype.piFinset I).filter fun Q ↦ MvPolynomial.eval Q (genericResultant d) = 0
  have hinj : ∃ f : projBoxSlice (ratMapLocus d)ᶜ r → Z, Function.Injective f := by
    refine ⟨fun P ↦ ⟨(projToPrimTuple P.1).1, ?_⟩, fun P₁ P₂ heq ↦ ?_⟩
    · rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ (abs_intCast_le_iff_mem_Icc (hr i)).mp (P.2.2 i), ?_⟩
      have hnot : P.1 ∉ ratMapLocus d := P.2.1
      rwa [mem_ratMapLocus_iff, not_not] at hnot
    · apply Subtype.ext
      have h1 : (projToPrimTuple P₁.1).1 = (projToPrimTuple P₂.1).1 :=
        Subtype.mk.inj heq
      have hval : projToPrimTuple P₁.1 = projToPrimTuple P₂.1 := Subtype.ext h1
      exact (primTupleEquivProj (2 * d + 1)).symm.injective hval
  obtain ⟨f, hf⟩ := hinj
  have : Finite Z := Finset.finite_toSet Z
  have hcardZ : Nat.card Z = Z.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hle_nat : projBoxCount (ratMapLocus d)ᶜ r ≤ Z.card := by
    rw [projBoxCount_def, ← hcardZ]
    exact Nat.card_le_card_of_injective f hf
  have hle_real : (projBoxCount (ratMapLocus d)ᶜ r : ℝ) ≤ (Z.card : ℝ) := by
    exact_mod_cast hle_nat
  refine hle_real.trans ((hsz I hI_nonempty).trans ?_)
  have hbox : (boxCount r : ℝ) = ∏ i : Fin (2 * d + 2), ((I i).card : ℝ) := by
    rw [boxCount_eq_prod hr, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hI_card i]; push_cast; ring
  rw [hbox]
  simp_rw [hI_card]
  exact le_rfl

/-- Partition identity `projBoxCount 𝒮 r + projBoxCount 𝒮ᶜ r = projSpaceBoxCount m r`. -/
theorem projBoxCount_add_compl {m : ℕ} (𝒮 : Set (ProjSpaceQ m)) (r : Fin (m + 1) → ℝ) :
    projBoxCount 𝒮 r + projBoxCount 𝒮ᶜ r = projSpaceBoxCount m r := by
  have hdisj : Disjoint (projBoxSlice 𝒮 r) (projBoxSlice 𝒮ᶜ r) :=
    Set.disjoint_left.mpr fun _ hP1 hP2 ↦ hP2.1 hP1.1
  have hunion : projBoxSlice 𝒮 r ∪ projBoxSlice 𝒮ᶜ r = projBoxSlice Set.univ r := by
    ext P
    simp only [Set.mem_union, mem_projBoxSlice_iff, Set.mem_compl_iff, Set.mem_univ, true_and]
    tauto
  rw [projBoxCount_def, projBoxCount_def, projSpaceBoxCount_def, projBoxCount_def, ← hunion,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Set.ncard_union_eq hdisj (finite_projBoxSlice 𝒮 r) (finite_projBoxSlice 𝒮ᶜ r)]

/-- Asymptotic count of rational maps `# ℛ^{(d)}(x)` of degree `d` and Weil height at most `x`
(`v5_Submitted.tex:385-400`). -/
theorem ratMapLocus_ballCount_asymp {d : ℕ} (hd : 2 ≤ d) :
    (fun x : ℝ ↦ (projBallCount (ratMapLocus d) x : ℝ) -
        1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re) * (2 * x) ^ (2 * d + 2))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (2 * d + 1) * Real.log x) := by
  obtain ⟨C, _, hcompl⟩ := exists_pos_projBoxCount_compl_ratMapLocus_le d
  have hdiff : (fun x : ℝ ↦ (projBallCount (ratMapLocus d) x : ℝ) -
        (projSpaceBallCount (2 * d + 1) x : ℝ))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (2 * d + 1) * Real.log x) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C * (2 * d + 2 : ℝ) * 3 ^ (2 * d + 1), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
    have hx1 : 1 ≤ x := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hx
    have hx0 : 0 ≤ x := zero_le_one.trans hx1
    have hlog : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hsum_nat := projBoxCount_add_compl (ratMapLocus d) (fun _ ↦ x)
    simp only [projBoxCount_const, projSpaceBoxCount_const] at hsum_nat
    have hsub : (projBallCount (ratMapLocus d) x : ℝ) -
        (projSpaceBallCount (2 * d + 1) x : ℝ) = -(projBallCount (ratMapLocus d)ᶜ x : ℝ) := by
      have hcast : (projBallCount (ratMapLocus d) x : ℝ) +
          (projBallCount (ratMapLocus d)ᶜ x : ℝ) = (projSpaceBallCount (2 * d + 1) x : ℝ) := by
        exact_mod_cast hsum_nat
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hsub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (mul_pos (pow_pos (by positivity) _) (lt_of_lt_of_le zero_lt_one hlog)),
      ← projBoxCount_const]
    have hc := hcompl (fun _ ↦ x) (fun _ ↦ hx0)
    have hbox : (boxCount (fun _ : Fin (2 * d + 2) ↦ x) : ℝ) =
        (2 * (⌊x⌋₊ : ℝ) + 1) ^ (2 * d + 2) := by
      rw [boxCount_eq_prod (fun _ ↦ hx0)]
      simp
    rw [hbox] at hc
    have hsum_eq : (∑ _i : Fin (2 * d + 2), 1 / (2 * (⌊x⌋₊ : ℝ) + 1)) =
        (2 * d + 2 : ℝ) / (2 * (⌊x⌋₊ : ℝ) + 1) := by
      simp [div_eq_mul_inv]
    rw [hsum_eq] at hc
    have h3x : 2 * (⌊x⌋₊ : ℝ) + 1 ≤ 3 * x := by
      have := Nat.floor_le hx0
      linarith
    have hpow_cancel : (2 * (⌊x⌋₊ : ℝ) + 1) ^ (2 * d + 2) *
        ((2 * d + 2 : ℝ) / (2 * (⌊x⌋₊ : ℝ) + 1)) =
        (2 * d + 2 : ℝ) * (2 * (⌊x⌋₊ : ℝ) + 1) ^ (2 * d + 1) := by
      have hne : 2 * (⌊x⌋₊ : ℝ) + 1 ≠ 0 := by positivity
      rw [pow_succ]
      field_simp [hne]
    rw [mul_assoc, hpow_cancel] at hc
    calc (projBoxCount (ratMapLocus d)ᶜ (fun _ ↦ x) : ℝ)
        ≤ C * ((2 * d + 2 : ℝ) * (2 * (⌊x⌋₊ : ℝ) + 1) ^ (2 * d + 1)) := hc
      _ ≤ C * ((2 * d + 2 : ℝ) * (3 * x) ^ (2 * d + 1)) := by gcongr
      _ = C * (2 * d + 2 : ℝ) * 3 ^ (2 * d + 1) * x ^ (2 * d + 1) := by rw [mul_pow]; ring
      _ ≤ C * (2 * d + 2 : ℝ) * 3 ^ (2 * d + 1) * (x ^ (2 * d + 1) * Real.log x) := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) hlog
  simpa using hdiff.add (schanuel_projCoeffSpace hd)

/-- `# ℙ^{2d+1}(ℚ, x) / (2x)^{2d+2}` converges to `1 / (2 ζ(2d+2))` as `x → ∞`. -/
theorem tendsto_projSpaceBallCount_div {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun x : ℝ ↦ (projSpaceBallCount (2 * d + 1) x : ℝ) / (2 * x) ^ (2 * d + 2))
      Filter.atTop (𝓝 (1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re))) := by
  have hO := schanuel_projSpaceQ_pow (m := 2 * d + 1) (by omega)
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hC, Filter.eventually_gt_atTop (max 1 (|C| / ε))] with x hxC hxmax
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hxmax
  have hx0 : 0 < x := zero_lt_one.trans hx1
  rw [Real.dist_eq]
  have hrew : (projSpaceBallCount (2 * d + 1) x : ℝ) / (2 * x) ^ (2 * d + 2) -
      1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re) =
      ((projSpaceBallCount (2 * d + 1) x : ℝ) -
        1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re) * (2 * x) ^ (2 * d + 2)) /
      (2 * x) ^ (2 * d + 2) := by
    have hne : (2 * x) ^ (2 * d + 2) ≠ 0 := by positivity
    field_simp [hne]
  rw [hrew, abs_div, abs_of_pos (by positivity : 0 < (2 * x) ^ (2 * d + 2))]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hx0 _)] at hxC
  have hC_lt : |C| / x < ε := by
    have hgt : |C| / ε < x := lt_of_le_of_lt (le_max_right _ _) hxmax
    rwa [div_lt_iff₀ hx0, mul_comm, ← div_lt_iff₀ hε]
  calc |(projSpaceBallCount (2 * d + 1) x : ℝ) -
          1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re) * (2 * x) ^ (2 * d + 2)| /
        (2 * x) ^ (2 * d + 2)
      ≤ (|C| * x ^ (2 * d + 1)) / (2 * x) ^ (2 * d + 2) := by
        gcongr
        exact hxC.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    _ = |C| / (2 ^ (2 * d + 2) * x) := by
        rw [mul_pow, pow_succ x (2 * d + 1)]
        have hx_ne : x ^ (2 * d + 1) ≠ 0 := by positivity
        field_simp [hx_ne]
    _ ≤ |C| / x := by
        gcongr
        have h2 : (1 : ℝ) ≤ 2 ^ (2 * d + 2) := one_le_pow₀ (by norm_num)
        nlinarith
    _ < ε := hC_lt

/-- `# ℛ^{(d)}(x) / # ℙ^{2d+1}(ℚ, x) → 1` as `x → ∞` (`v5_Submitted.tex:388-390`). -/
theorem tendsto_ratMapLocus_div_projSpaceBallCount {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun x : ℝ ↦
        (projBallCount (ratMapLocus d) x : ℝ) / (projSpaceBallCount (2 * d + 1) x : ℝ))
      Filter.atTop (𝓝 1) := by
  have hden := tendsto_projSpaceBallCount_div hd
  have h1lt : (1 : ℝ) < ((2 * d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * d + 2)
  have hzeta_pos : 0 < (riemannZeta (2 * d + 2 : ℕ)).re := by
    simpa using riemannZeta_re_pos_of_one_lt h1lt
  have hlim_ne : (1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re) : ℝ) ≠ 0 := by positivity
  have hnum : Tendsto
      (fun x : ℝ ↦ (projBallCount (ratMapLocus d) x : ℝ) / (2 * x) ^ (2 * d + 2))
      Filter.atTop (𝓝 (1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re))) := by
    obtain ⟨C, hO⟩ := Asymptotics.isBigO_iff.mp (ratMapLocus_ballCount_asymp hd)
    have hlog_o : Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (𝓝 0) := by
      simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have herr0 : Tendsto (fun x : ℝ ↦
        ((projBallCount (ratMapLocus d) x : ℝ) -
          1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re) * (2 * x) ^ (2 * d + 2)) /
        (2 * x) ^ (2 * d + 2)) Filter.atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hlog_o.const_mul (|C| / 2 ^ (2 * d + 2)))
      filter_upwards [hO, Filter.eventually_ge_atTop (Real.exp 1)] with x hxO hx
      have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
      have hlog : 0 < Real.log x := lt_of_lt_of_le zero_lt_one
        (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (2 * x) ^ (2 * d + 2))]
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (mul_pos (pow_pos hx0 _) hlog)] at hxO
      calc |(projBallCount (ratMapLocus d) x : ℝ) -
              1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re) * (2 * x) ^ (2 * d + 2)| /
            (2 * x) ^ (2 * d + 2)
          ≤ (|C| * (x ^ (2 * d + 1) * Real.log x)) / (2 * x) ^ (2 * d + 2) := by
            gcongr
            exact hxO.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
        _ = (|C| / 2 ^ (2 * d + 2)) * (Real.log x / x) := by
            rw [mul_pow, pow_succ x (2 * d + 1)]
            have hx_ne : x ^ (2 * d + 1) ≠ 0 := by positivity
            field_simp [hx_ne]
    have hadd := herr0.add (tendsto_const_nhds (x := 1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re)))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    have hne : (2 * x) ^ (2 * d + 2) ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hdiv := hnum.div hden hlim_ne
  rw [div_self hlim_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hne : (2 * x) ^ (2 * d + 2) ≠ 0 := by positivity
  dsimp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ hne _ _

end Papers.arxiv_2408_15648
