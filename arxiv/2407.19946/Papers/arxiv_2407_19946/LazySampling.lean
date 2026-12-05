module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mate Soos, Uddalok Sarkar, Divesh Aggarwal,
   Sourav Chakraborty, Kuldeep S. Meel, Maciej Obremski, "Engineering an Efficient Approximate
   DNF-Counter", arXiv:2407.19946, https://arxiv.org/abs/2407.19946. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Logics.Propositional.DNF.ModelCount
public import Mathlib.Data.Multiset.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# DNF Solution Sets and Lazy Sample Generation

Formalization of DNF solution-set counting on `Fin n` variables (reusing `Cslib.Logic.PL.DNF`,
`Cslib.Logic.PL.Term`, `Cslib.Logic.PL.Term.width`, `Cslib.Logic.PL.Term.consistent`, and
`Cslib.Logic.PL.DNF.modelCount`) and Algorithm 6 (`alg:generatesamples`, `GenerateSamples` /
`ConstructLazySample`, `main.tex:394-414`) from `arXiv:2407.19946`.

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2407_19946.solCube`: satisfying assignments `Sol(F^i)` of a cube over `Fin n`.
* `Papers.arxiv_2407_19946.solDNF`: satisfying assignments `Sol(F)` of a DNF over `Fin n`.
* `Papers.arxiv_2407_19946.LazySample`: partial assignment `Fin n → Option Bool`
  (`some true = TRUE`, `some false = FALSE`, `none = MARK`, `main.tex:411`).
* `Papers.arxiv_2407_19946.constructLazySample`, `Papers.arxiv_2407_19946.generateSamples`:
  `ConstructLazySample` and Algorithm 6 (`GenerateSamples`, `main.tex:394-404`).
* `Papers.arxiv_2407_19946.realizeLazySample`, `Papers.arxiv_2407_19946.lazyCheckCube`,
  `Papers.arxiv_2407_19946.lazySurvivesList`: on-demand resolution of `MARK` variables against
  arriving cubes (`main.tex:413`).

## Main results

* `Papers.arxiv_2407_19946.card_solCube_of_consistent`: `|Sol(c)| = 2 ^ (n - c.width)`.
* `Papers.arxiv_2407_19946.card_solDNF_eq_two_pow_mul_modelCount`: bridge to
  `Cslib.Logic.PL.DNF.modelCount`.
* `Papers.arxiv_2407_19946.realizeLazySample_constructLazySample`: realizing a lazy sample from
  a consistent cube `c` yields the exact uniform distribution on `Sol(c)`.
* `Papers.arxiv_2407_19946.lazyCheckCube_bind_realize`,
  `Papers.arxiv_2407_19946.lazySurvivesList_constructLazySample`: lazy on-demand variable
  resolution is distributionally identical to eager uniform sampling from `Sol(c)`.
-/

public section

namespace Papers.arxiv_2407_19946

open Cslib.Logic.PL

/-! ### DNF solution sets over `Fin n` variables -/

/-- Satisfying assignments `Sol(c) ⊆ (Fin n → Bool)` of a cube `c : Term (Fin n)`. -/
def solCube (n : ℕ) (c : Term (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun σ ↦ c.eval σ = true

/-- Satisfying assignments `Sol(F) ⊆ (Fin n → Bool)` of a DNF formula `F : DNF (Fin n)`. -/
def solDNF (n : ℕ) (F : DNF (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun σ ↦ F.eval σ = true

/-- Membership characterization for `solCube`. -/
@[simp]
theorem mem_solCube {n : ℕ} {c : Term (Fin n)} {σ : Fin n → Bool} :
    σ ∈ solCube n c ↔ c.eval σ = true := by
  simp [solCube]

/-- Membership characterization for `solDNF`. -/
@[simp]
theorem mem_solDNF {n : ℕ} {F : DNF (Fin n)} {σ : Fin n → Bool} :
    σ ∈ solDNF n F ↔ F.eval σ = true := by
  simp [solDNF]

/-- The empty DNF formula has no satisfying assignments. -/
@[simp]
theorem solDNF_nil (n : ℕ) : solDNF n [] = ∅ := by
  ext σ; simp

/-- Every cube's solutions lie in the formula's solution set. -/
theorem solCube_subset_solDNF {n : ℕ} {F : DNF (Fin n)} {c : Term (Fin n)} (hc : c ∈ F) :
    solCube n c ⊆ solDNF n F := by
  intro σ hσ
  rw [mem_solDNF, DNF.eval_eq_true_iff]
  exact ⟨c, hc, mem_solCube.mp hσ⟩

/-- Prefix solution sets grow by taking union with the next cube
(`S_{i+1} = S_i ∪ Sol(F^{i+1})`). -/
theorem solDNF_take_succ {n : ℕ} (F : DNF (Fin n)) {i : ℕ} (hi : i < F.length) :
    solDNF n (F.take (i + 1)) = solDNF n (F.take i) ∪ solCube n F[i] := by
  ext σ
  simp only [mem_solDNF, Finset.mem_union, mem_solCube, List.take_succ_eq_append_getElem hi,
    DNF.eval_append, DNF.eval_cons, DNF.eval_nil, Bool.or_false, Bool.or_eq_true]

/-- Prefix solution sets are subsets of the full solution set. -/
theorem solDNF_take_subset {n : ℕ} (F : DNF (Fin n)) (i : ℕ) :
    solDNF n (F.take i) ⊆ solDNF n F := by
  intro σ hσ
  rw [mem_solDNF, DNF.eval_eq_true_iff] at hσ ⊢
  obtain ⟨c, hc, heval⟩ := hσ
  exact ⟨c, List.mem_of_mem_take hc, heval⟩

private lemma wordAssignment_finRange {n : ℕ} (x : Fin (List.finRange n).length → Bool) :
    wordAssignment (List.finRange n) (List.ofFn x) =
      fun v : Fin n ↦ x (Fin.cast (List.length_finRange.symm) v) := by
  funext v
  simp only [wordAssignment, List.idxOf_finRange, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have hv : (v : ℕ) < (List.finRange n).length := by simp
  simp only [hv, ↓reduceDIte, Option.getD_some]
  rfl

/-- A consistent cube `c` over `n` variables has exactly `2 ^ (n - c.width)` satisfying
assignments (`main.tex:348`). -/
theorem card_solCube_of_consistent {n : ℕ} {c : Term (Fin n)} (hc : c.consistent = true) :
    (solCube n c).card = 2 ^ (n - c.width) := by
  have h := card_filter_eval_eq_two_pow (vs := List.finRange n) (List.nodup_finRange n)
    (fun l _ ↦ List.mem_finRange l.1) hc
  let e : (Fin n → Bool) ≃ (Fin (List.finRange n).length → Bool) :=
    Equiv.arrowCongr (finCongr List.length_finRange.symm) (Equiv.refl Bool)
  calc (solCube n c).card
      = (Finset.univ.filter fun y : Fin (List.finRange n).length → Bool ↦
          c.eval (wordAssignment (List.finRange n) (List.ofFn y)) = true).card := by
        refine Finset.card_equiv e fun σ ↦ ?_
        simp only [mem_solCube, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [wordAssignment_finRange]
        have heq : (fun v : Fin n ↦ e σ (Fin.cast List.length_finRange.symm v)) = σ := by
          funext v
          simp [e]
        rw [heq]
    _ = 2 ^ ((List.finRange n).length - c.width) := h
    _ = 2 ^ (n - c.width) := by rw [List.length_finRange]

/-- A consistent cube over `n` variables has at least one satisfying assignment. -/
theorem solCube_nonempty_of_consistent {n : ℕ} {c : Term (Fin n)} (hc : c.consistent = true) :
    (solCube n c).Nonempty := by
  rw [← Finset.card_pos, card_solCube_of_consistent hc]
  exact Nat.two_pow_pos _

/-- Width of a cube on `Fin n` is at most `n`. -/
theorem term_width_le {n : ℕ} (c : Term (Fin n)) : c.width ≤ n := by
  simpa only [List.length_finRange] using
    Term.width_le_length (vs := List.finRange n) (List.nodup_finRange n)
      (fun l _ ↦ List.mem_finRange l.1)

/-- Bridge between `solDNF n F` (over all `n` variables) and `Cslib.Logic.PL.DNF.modelCount F`
(over the distinct variables appearing in `F`). -/
theorem card_solDNF_eq_two_pow_mul_modelCount {n : ℕ} (F : DNF (Fin n)) :
    (solDNF n F).card = 2 ^ (n - CNF.numVars F) * DNF.modelCount F := by
  classical
  let J : Finset (Fin n) := (CNF.vars F).toFinset
  let e := Equiv.piEquivPiSubtypeProd (fun v : Fin n ↦ v ∈ J) (fun _ ↦ Bool)
  have hcard_J : J.card = CNF.numVars F := by
    dsimp only [J]
    rw [← CNF.distinctVars_toFinset, List.toFinset_card_of_nodup (CNF.nodup_distinctVars F),
      CNF.length_distinctVars]
  have hcard_compl : Fintype.card {v : Fin n // v ∉ J} = n - CNF.numVars F := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard_J]
  rw [solDNF, DNF.modelCount, Finset.card_filter, Finset.card_filter,
    ← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hcongr : ∀ (τ : {v : Fin n // v ∈ J} → Bool) (ρ : {v : Fin n // v ∉ J} → Bool),
      DNF.eval (e.symm (τ, ρ)) F = DNF.eval (CNF.extendAssignment F τ) F := by
    intro τ ρ
    refine DNF.eval_congr fun v hv ↦ ?_
    have hvJ : v ∈ J := List.mem_toFinset.mpr hv
    rw [CNF.extendAssignment_of_mem τ hv]
    simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, hvJ, dite_true]
  simp_rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    hcard_compl, smul_eq_mul, ← Finset.mul_sum]
  rfl

/-! ### Lazy sample representation and Algorithm 6 (`main.tex:394-414`) -/

/-- A lazy sample (`main.tex:411`): a map from variables `Fin n` to `{TRUE, FALSE, MARK}`,
represented canonically by `Option Bool` (`some true = TRUE`, `some false = FALSE`,
`none = MARK`). -/
abbrev LazySample (n : ℕ) : Type := Fin n → Option Bool

/-- `ConstructLazySample(c)` (`main.tex:411`): fixes every variable occurring in `c` to its
literal polarity and assigns `none` (`MARK`) to every other variable. -/
def constructLazySample {n : ℕ} (c : Term (Fin n)) : LazySample n :=
  fun v ↦ if c.any (fun l ↦ l.1 == v) then some (c.any (fun l ↦ l.1 == v && l.2)) else none

/-- Algorithm 6 (`alg:generatesamples`, `GenerateSamples(F^i, N_i)`, `main.tex:394-404`):
constructs a multiset of `N` copies of `ConstructLazySample(c)`. -/
def generateSamples {n : ℕ} (c : Term (Fin n)) (N : ℕ) : Multiset (LazySample n) :=
  Multiset.replicate N (constructLazySample c)

/-- Cardinality of `generateSamples c N` is `N`. -/
@[simp]
theorem card_generateSamples {n : ℕ} (c : Term (Fin n)) (N : ℕ) :
    (generateSamples c N).card = N :=
  Multiset.card_replicate N _

/-- Eagerly realize a lazy sample `s` by filling every `MARK` (`none`) coordinate independently
and uniformly at random in `Bool`. -/
noncomputable def realizeLazySample {n : ℕ} (s : LazySample n) : PMF (Fin n → Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map fun σ v ↦ (s v).getD (σ v)

/-- Realizing `constructLazySample c` fills `MARK` entries using `Term.force`. -/
theorem constructLazySample_getD {n : ℕ} (c : Term (Fin n)) (σ : Fin n → Bool) (v : Fin n) :
    (constructLazySample c v).getD (σ v) = c.force σ v := by
  simp only [constructLazySample, Term.force]
  split_ifs <;> rfl

/-- Realizing `ConstructLazySample(c)` for a consistent cube `c` produces the exact uniform
distribution over `Sol(c)` (`main.tex:410-413`). -/
theorem realizeLazySample_constructLazySample {n : ℕ} {c : Term (Fin n)}
    (hc : c.consistent = true) :
    realizeLazySample (constructLazySample c) =
      Cslib.Probability.PMF.uniformOfFinset (solCube n c) (solCube_nonempty_of_consistent hc) := by
  have hfun : (fun σ : Fin n → Bool ↦ fun v : Fin n ↦ (constructLazySample c v).getD (σ v)) =
      c.force := by
    funext σ v
    exact constructLazySample_getD c σ v
  ext σ₀
  rw [realizeLazySample, hfun, PMF.map_apply, Cslib.Probability.PMF.uniformOfFinset_apply]
  rw [tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply]
  have hrewrite : ∑ σ : Fin n → Bool,
      (if σ₀ = c.force σ then (Fintype.card (Fin n → Bool) : ENNReal)⁻¹ else 0) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ c.force σ = σ₀),
        (Fintype.card (Fin n → Bool) : ENNReal)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h : c.force σ = σ₀
    · rw [ite_eq_left_iff.mpr fun hne ↦ absurd h.symm hne,
        ite_eq_left_iff.mpr fun hne ↦ absurd h hne]
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm h,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
  rw [hrewrite, Finset.sum_const, nsmul_eq_mul]
  let e : (Fin n → Bool) ≃ (Fin (List.finRange n).length → Bool) :=
    Equiv.arrowCongr (finCongr List.length_finRange.symm) (Equiv.refl Bool)
  have hcard_force_raw := card_filter_force (vs := List.finRange n) (List.nodup_finRange n)
    (t := c) (fun l _ ↦ List.mem_finRange l.1) (fun τ ↦ τ = σ₀)
  simp only [wordAssignment_finRange, Term.eval_force hc, true_and] at hcard_force_raw
  have hcard_lhs :
      (Finset.univ.filter fun σ : Fin n → Bool ↦ c.force σ = σ₀).card =
      (Finset.univ.filter fun x : Fin (List.finRange n).length → Bool ↦
        c.force (fun v : Fin n ↦ x (Fin.cast List.length_finRange.symm v)) = σ₀).card := by
    refine Finset.card_equiv e fun σ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : (fun v : Fin n ↦ e σ (Fin.cast List.length_finRange.symm v)) = σ := by
      funext v; simp [e]
    rw [heq]
  have hcard_rhs :
      (Finset.univ.filter fun y : Fin n → Bool ↦ c.eval y = true ∧ y = σ₀).card =
      (Finset.univ.filter fun y : Fin (List.finRange n).length → Bool ↦
        c.eval (fun v : Fin n ↦ y (Fin.cast List.length_finRange.symm v)) = true ∧
          (fun v : Fin n ↦ y (Fin.cast List.length_finRange.symm v)) = σ₀).card := by
    refine Finset.card_equiv e fun σ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : (fun v : Fin n ↦ e σ (Fin.cast List.length_finRange.symm v)) = σ := by
      funext v; simp [e]
    rw [heq]
  have hcard_force : (Finset.univ.filter fun σ : Fin n → Bool ↦ c.force σ = σ₀).card =
      2 ^ c.width * (Finset.univ.filter fun y : Fin n → Bool ↦ c.eval y = true ∧ y = σ₀).card := by
    rw [hcard_lhs, hcard_force_raw, ← hcard_rhs]
  have hcard_univ : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp
  have hsplit : 2 ^ n = 2 ^ c.width * 2 ^ (n - c.width) := by
    rw [← pow_add, Nat.add_sub_cancel' (term_width_le c)]
  by_cases hmem : σ₀ ∈ solCube n c
  · simp only [hmem, ↓reduceIte]
    have heval : c.eval σ₀ = true := mem_solCube.mp hmem
    have hsingle : (Finset.univ.filter fun y : Fin n → Bool ↦ c.eval y = true ∧ y = σ₀) =
        {σ₀} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ heval, h⟩⟩
    rw [hsingle, Finset.card_singleton, mul_one] at hcard_force
    rw [hcard_force, hcard_univ, card_solCube_of_consistent hc, hsplit, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'))
        (Or.inl (ENNReal.natCast_ne_top _)),
      ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne')
        (ENNReal.natCast_ne_top _), one_mul]
  · simp only [hmem, ↓reduceIte]
    have hne : c.eval σ₀ ≠ true := fun h ↦ hmem (mem_solCube.mpr h)
    have hempty : (Finset.univ.filter fun y : Fin n → Bool ↦ c.eval y = true ∧ y = σ₀) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hy heq
      exact hne (heq ▸ hy)
    rw [hempty, Finset.card_empty, mul_zero] at hcard_force
    rw [hcard_force, Nat.cast_zero, zero_mul]

/-- Resolve all `MARK` (`none`) variables of `s` that appear in cube `c` using random bits `σ`
(`main.tex:413`). Variables already assigned remain unchanged, and unassigned variables outside
`c` remain `MARK` (`none`). -/
def resolveForCube {n : ℕ} (s : LazySample n) (c : Term (Fin n)) (σ : Fin n → Bool) :
    LazySample n :=
  fun v ↦
    match s v with
    | some b => some b
    | none => if c.any (fun l ↦ l.1 == v) then some (σ v) else none

/-- Check whether a lazy sample `s` (whose variables appearing in `c` have been resolved)
satisfies cube `c` (`main.tex:413`). -/
def lazySatisfiesCube {n : ℕ} (s : LazySample n) (c : Term (Fin n)) : Bool :=
  c.all fun l ↦ s l.1 == some l.2

/-- Single lazy check of sample `s` against arriving cube `c` (`main.tex:413`): resolves `MARK`
variables occurring in `c` uniformly at random, returning `(hit, s')`. -/
noncomputable def lazyCheckCube {n : ℕ} (s : LazySample n) (c : Term (Fin n)) :
    PMF (Bool × LazySample n) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map fun σ ↦
    let s' := resolveForCube s c σ
    (lazySatisfiesCube s' c, s')

private lemma lazySatisfiesCube_resolveForCube {n : ℕ} (s : LazySample n) (c : Term (Fin n))
    (σ₁ σ₂ : Fin n → Bool) :
    lazySatisfiesCube (resolveForCube s c σ₁) c =
      c.eval (fun v ↦ (resolveForCube s c σ₁ v).getD (σ₂ v)) := by
  rw [Bool.eq_iff_iff]
  simp only [lazySatisfiesCube, Term.eval, List.all_eq_true, Literal.eval]
  refine forall₂_congr fun l hl ↦ ?_
  have hany : c.any (fun l' ↦ l'.1 == l.1) = true :=
    List.any_eq_true.mpr ⟨l, hl, beq_self_eq_true l.1⟩
  simp only [resolveForCube]
  cases hsv : s l.1 with
  | none =>
    simp [hany]
  | some b =>
    simp

private def swapOnPred {n : ℕ} (P : Fin n → Bool) :
    (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) where
  toFun p := (fun v ↦ if P v then p.1 v else p.2 v, fun v ↦ if P v then p.2 v else p.1 v)
  invFun p := (fun v ↦ if P v then p.1 v else p.2 v, fun v ↦ if P v then p.2 v else p.1 v)
  left_inv p := by
    ext v <;> cases hP : P v <;> simp [hP]
  right_inv p := by
    ext v <;> cases hP : P v <;> simp [hP]

/-- **Lazy-eager equivalence for a single cube check** (`main.tex:413`): resolving `MARK`
variables of `s` needed by `c` on demand and then realizing the remaining `MARK` variables has the
exact same joint distribution of `(s ⊨ c, realization)` as eagerly realizing `s` upfront. -/
theorem lazyCheckCube_bind_realize {n : ℕ} (s : LazySample n) (c : Term (Fin n)) :
    (lazyCheckCube s c).bind (fun p ↦ (realizeLazySample p.2).map fun σ ↦ (p.1, σ)) =
      (realizeLazySample s).map fun σ ↦ (c.eval σ, σ) := by
  let P : Fin n → Bool := fun v ↦ c.any (fun l ↦ l.1 == v)
  have hcombine : ∀ (σ₁ σ₂ : Fin n → Bool) (v : Fin n),
      (resolveForCube s c σ₁ v).getD (σ₂ v) =
        (s v).getD ((swapOnPred P (σ₁, σ₂)).1 v) := by
    intro σ₁ σ₂ v
    simp only [resolveForCube, swapOnPred, Equiv.coe_fn_mk, P]
    cases hsv : s v with
    | some b => rfl
    | none =>
      cases hPv : c.any (fun l ↦ l.1 == v) <;> rfl
  rw [lazyCheckCube, realizeLazySample, PMF.bind_map, PMF.map_comp]
  simp only [realizeLazySample, PMF.map_comp, Function.comp_def]
  have hlhs :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun σ₁ ↦
        (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map fun σ₂ ↦
          (lazySatisfiesCube (resolveForCube s c σ₁) c,
            fun v ↦ (resolveForCube s c σ₁ v).getD (σ₂ v))) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun σ₁ ↦
        (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map fun σ₂ ↦
          (fun τ ↦ (c.eval (fun v ↦ (s v).getD (τ v)), fun v ↦ (s v).getD (τ v)))
            (swapOnPred P (σ₁, σ₂)).1) := by
    congr 1
    funext σ₁
    congr 1
    funext σ₂
    have heq : (fun v ↦ (resolveForCube s c σ₁ v).getD (σ₂ v)) =
        (fun v ↦ (s v).getD ((swapOnPred P (σ₁, σ₂)).1 v)) :=
      funext (hcombine σ₁ σ₂)
    rw [lazySatisfiesCube_resolveForCube, heq]
  rw [hlhs]
  have hmap :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun σ₁ ↦
        (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map fun σ₂ ↦
          (fun τ ↦ (c.eval (fun v ↦ (s v).getD (τ v)), fun v ↦ (s v).getD (τ v)))
            (swapOnPred P (σ₁, σ₂)).1) =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun σ₁ ↦
        (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map fun σ₂ ↦
          (swapOnPred P (σ₁, σ₂)).1).map
          (fun τ ↦ (c.eval (fun v ↦ (s v).getD (τ v)), fun v ↦ (s v).getD (τ v)))) := by
    rw [PMF.map_bind]
    congr 1
    funext σ₁
    rw [PMF.map_comp]
    rfl
  rw [hmap, Cslib.Probability.PMF.uniformOfFintype_bind_map_fst_equiv (swapOnPred P)]

/-- Marginal survival indicator of `lazyCheckCube s c` equals eager evaluation of `c`. -/
theorem lazyCheckCube_map_fst {n : ℕ} (s : LazySample n) (c : Term (Fin n)) :
    (lazyCheckCube s c).map Prod.fst = (realizeLazySample s).map (fun σ ↦ c.eval σ) := by
  have h := congrArg (PMF.map Prod.fst) (lazyCheckCube_bind_realize s c)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h
  have hconst : ∀ a : Bool × LazySample n,
      (realizeLazySample a.2).map (fun _ ↦ a.1) = PMF.pure a.1 :=
    fun a ↦ PMF.map_const (realizeLazySample a.2) a.1
  simp_rw [hconst] at h
  rw [← PMF.bind_pure_comp (f := Prod.fst)]
  exact h

/-- Sequentially test whether a lazy sample `s` survives (is never removed by) a list of arriving
cubes `cs` (`main.tex:349-353, 413`), resolving `MARK` variables lazily at each cube. -/
noncomputable def lazySurvivesList {n : ℕ} : LazySample n → List (Term (Fin n)) → PMF Bool
  | _, [] => PMF.pure true
  | s, c :: cs =>
    (lazyCheckCube s c).bind fun p ↦
      if p.1 then PMF.pure false else lazySurvivesList p.2 cs

/-- Multi-cube lazy-eager equivalence: the probability that `s` survives a sequence of arriving
cubes `cs` under lazy on-demand resolution equals the eager probability that its realization
satisfies none of `cs`. -/
theorem lazySurvivesList_eq_realize {n : ℕ} (cs : List (Term (Fin n))) (s : LazySample n) :
    lazySurvivesList s cs = (realizeLazySample s).map fun σ ↦ !cs.any (Term.eval σ) := by
  induction cs generalizing s with
  | nil =>
    rw [lazySurvivesList]
    exact (PMF.map_const (realizeLazySample s) true).symm
  | cons c cs ih =>
    rw [lazySurvivesList]
    have hstep : ∀ p : Bool × LazySample n,
        (if p.1 then PMF.pure false else lazySurvivesList p.2 cs) =
          (realizeLazySample p.2).map fun σ ↦ !(p.1 || cs.any (Term.eval σ)) := by
      intro p
      cases hp : p.1
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, ih]
      · simp only [↓reduceIte, Bool.true_or, Bool.not_true]
        exact (PMF.map_const (realizeLazySample p.2) false).symm
    simp_rw [hstep]
    have hreassoc :
        ((lazyCheckCube s c).bind fun p ↦
          (realizeLazySample p.2).map fun σ ↦ !(p.1 || cs.any (Term.eval σ))) =
        ((lazyCheckCube s c).bind fun p ↦
          (realizeLazySample p.2).map fun σ ↦ (p.1, σ)).map
          (fun q ↦ !(q.1 || cs.any (Term.eval q.2))) := by
      rw [PMF.map_bind]
      congr 1
      funext p
      rw [PMF.map_comp]
      rfl
    rw [hreassoc, lazyCheckCube_bind_realize, PMF.map_comp]
    rfl

/-- For any consistent cube `c`, lazy sample generation (`ConstructLazySample(c)`) followed by
on-demand checks against future cubes `cs` has the exact same survival distribution as eager
uniform sampling from `Sol(c)`. -/
theorem lazySurvivesList_constructLazySample {n : ℕ} {c : Term (Fin n)}
    (hc : c.consistent = true) (cs : List (Term (Fin n))) :
    lazySurvivesList (constructLazySample c) cs =
      (Cslib.Probability.PMF.uniformOfFinset (solCube n c)
        (solCube_nonempty_of_consistent hc)).map
        fun σ ↦ !cs.any (Term.eval σ) := by
  rw [lazySurvivesList_eq_realize, realizeLazySample_constructLazySample hc]

end Papers.arxiv_2407_19946
