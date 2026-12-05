module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10277.DegreeClosure
public import Papers.arxiv_2405_10277.InputReduction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Affine Input Composition for Polynomials and `AC[⊕]` Circuits

Formalizes the affine precomposition lemmas used in Theorems 6.5 (`thm:dispPolys`), 6.6
(`thm:dispCkts`), and 8.3 (`thm:extrForSources`) of Golovnev, Guo, Hatami, Nagargoje, and Yan,
*Hilbert Functions and Low-Degree Randomness Extractors* (`arXiv:2405.10277`):

* `isDegreeMap_comp_affine`: precomposing a degree-`d` polynomial map `𝔽_2^m → 𝔽_2^n` with an
  affine map `L : 𝔽_2^r → 𝔽_2^m` preserves degree `≤ d`.
* `isACPlusCircuitMap_comp_affine`: precomposing a size-`≤ s` `AC[⊕]` circuit `𝔽_2^m → 𝔽_2^n` with
  an affine map `L : 𝔽_2^r → 𝔽_2^m` produces an `AC[⊕]` circuit of size at most
  `2 + (r + 1) * s + n`.
-/

public section

namespace Papers.arxiv_2405_10277

open Finset

section AffineComposition

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem boolEquivZMod2_symm_eq_true_iff (z : ZMod 2) :
    boolEquivZMod2.symm z = true ↔ z = 1 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl
  · simp [boolEquivZMod2_symm_zero]
  · simp [boolEquivZMod2_symm_one]

private theorem boolEquivZMod2_symm_eq_false_iff (z : ZMod 2) :
    boolEquivZMod2.symm z = false ↔ z ≠ 1 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl
  · simp [boolEquivZMod2_symm_zero]
  · simp [boolEquivZMod2_symm_one]

private theorem boolEquivZMod2_symm_eq_decide (z : ZMod 2) :
    boolEquivZMod2.symm z = decide (z = 1) := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl
  · simp [boolEquivZMod2_symm_zero]
  · simp [boolEquivZMod2_symm_one]

/-- Multilinear reduction of an exponent vector over `𝔽_2`: map positive exponents to `1`. -/
private noncomputable def reduceExp {r : ℕ} (e : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  e.mapRange (fun k => if k = 0 then 0 else 1) (by simp)

private theorem reduceExp_mem_bounded {r d : ℕ} {e : Fin r →₀ ℕ} (he : e.degree ≤ d) :
    reduceExp e ∈ boundedExponents 2 r d := by
  rw [mem_boundedExponents]
  constructor
  · intro i
    simp only [reduceExp, Finsupp.mapRange_apply]
    split_ifs <;> omega
  · rw [finsupp_degree_eq_sum] at he ⊢
    refine (Finset.sum_le_sum fun i _ => ?_).trans he
    simp only [reduceExp, Finsupp.mapRange_apply]
    split_ifs with h <;> omega

private theorem eval_monomial_reduceExp {r : ℕ} (u : Fin r → ZMod 2) (e : Fin r →₀ ℕ) :
    MvPolynomial.eval u (MvPolynomial.monomial (reduceExp e) (1 : ZMod 2)) =
      MvPolynomial.eval u (MvPolynomial.monomial e (1 : ZMod 2)) := by
  simp only [MvPolynomial.eval_monomial, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [reduceExp, Finsupp.mapRange_apply]
  split_ifs with h
  · rw [h]
  · rcases zmod2_eq_zero_or_one (u i) with h0 | h1
    · rw [h0, pow_one, zero_pow h]
    · rw [h1, one_pow, one_pow]

/-- Every polynomial `q ∈ 𝔽_2[X_1, ..., X_r]` of total degree `≤ d` agrees on `𝔽_2^r` with some
multilinear polynomial `p ∈ F2Poly r d`. -/
theorem exists_f2Poly_eval_eq {r d : ℕ} (q : MvPolynomial (Fin r) (ZMod 2))
    (hq : q.totalDegree ≤ d) :
    ∃ p : F2Poly r d, ∀ u : Fin r → ZMod 2, MvPolynomial.eval u p.1 = MvPolynomial.eval u q := by
  let pPoly : MvPolynomial (Fin r) (ZMod 2) :=
    ∑ e ∈ q.support, MvPolynomial.C (q.coeff e) * MvPolynomial.monomial (reduceExp e) 1
  have hp_mem : pPoly ∈ F2Poly r d := by
    refine Submodule.sum_mem _ fun e he => ?_
    have he_deg : e.degree ≤ d := le_trans (MvPolynomial.le_totalDegree he) hq
    have hmon : MvPolynomial.monomial (reduceExp e) (1 : ZMod 2) ∈ F2Poly r d := by
      rw [mem_f2Poly]
      intro e' he'
      have hsupp := MvPolynomial.support_monomial_subset he'
      have heq : e' = reduceExp e := Finset.mem_singleton.mp hsupp
      subst heq
      simpa [ZMod.card] using reduceExp_mem_bounded he_deg
    simpa [Algebra.smul_def] using Submodule.smul_mem (F2Poly r d) (q.coeff e) hmon
  refine ⟨⟨pPoly, hp_mem⟩, fun u => ?_⟩
  conv_rhs => rw [q.as_sum]
  simp only [pPoly, map_sum, map_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_monomial_reduceExp, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]

/-- Precomposing a degree-`d` polynomial map `f : 𝔽_2^m → 𝔽_2^n` with an affine map
`L : 𝔽_2^r → 𝔽_2^m` produces a degree-`d` polynomial map `𝔽_2^r → 𝔽_2^n`. -/
theorem isDegreeMap_comp_affine {r m n d : ℕ} {f : (Fin m → ZMod 2) → (Fin n → ZMod 2)}
    (hf : IsDegreeMap d f) (L : AffMap r m) :
    IsDegreeMap d (f ∘ applyAff L) := by
  rw [isDegreeMap_iff] at hf ⊢
  intro j
  obtain ⟨p, hp⟩ := hf j
  let lin : Fin m → MvPolynomial (Fin r) (ZMod 2) := fun i =>
    (∑ c : Fin r, MvPolynomial.C (L.1 i c) * MvPolynomial.X c) + MvPolynomial.C (L.2 i)
  have hsum_deg : ∀ {ι : Type} (U : Finset ι) (g : ι → MvPolynomial (Fin r) (ZMod 2)) (k : ℕ),
      (∀ c ∈ U, (g c).totalDegree ≤ k) → (∑ c ∈ U, g c).totalDegree ≤ k := by
    intro ι U g k hgk
    classical
    induction U using Finset.induction_on with
    | empty => simp
    | @insert c U hc ih =>
      rw [Finset.sum_insert hc]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hgk c (Finset.mem_insert_self _ _))
          (ih fun c' hc' => hgk c' (Finset.mem_insert_of_mem hc')))
  have hprod_deg : ∀ {ι : Type} (U : Finset ι) (g : ι → MvPolynomial (Fin r) (ZMod 2)),
      (∏ c ∈ U, g c).totalDegree ≤ ∑ c ∈ U, (g c).totalDegree := by
    intro ι U g
    classical
    induction U using Finset.induction_on with
    | empty => simp
    | @insert c U hc ih =>
      rw [Finset.prod_insert hc, Finset.sum_insert hc]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
  have hlin_deg : ∀ i : Fin m, (lin i).totalDegree ≤ 1 := by
    intro i
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
    refine hsum_deg _ _ 1 fun c _ => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp
  let q := MvPolynomial.aeval lin p.1
  have hq_deg : q.totalDegree ≤ d := by
    have hq_sum : q = ∑ e ∈ p.1.support,
        MvPolynomial.C (p.1.coeff e) * ∏ i : Fin m, (lin i) ^ (e i) := by
      conv_lhs => rw [show q = MvPolynomial.aeval lin p.1 from rfl, p.1.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [hq_sum]
    refine hsum_deg _ _ d fun e he => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hpow_le : ∀ i : Fin m, ((lin i) ^ (e i)).totalDegree ≤ e i := by
      intro i
      induction (e i) with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih (hlin_deg i))
    calc (∏ i : Fin m, (lin i) ^ (e i)).totalDegree
        ≤ ∑ i : Fin m, ((lin i) ^ (e i)).totalDegree := hprod_deg _ _
      _ ≤ ∑ i : Fin m, e i := Finset.sum_le_sum fun i _ => hpow_le i
      _ = e.degree := (finsupp_degree_eq_sum e).symm
      _ ≤ p.1.totalDegree := MvPolynomial.le_totalDegree he
      _ ≤ d := eval_fqPoly_totalDegree_le p
  obtain ⟨p', hp'⟩ := exists_f2Poly_eval_eq q hq_deg
  refine ⟨p', fun u => ?_⟩
  rw [hp' u]
  have heval_aeval : ∀ g : MvPolynomial (Fin m) (ZMod 2),
      MvPolynomial.eval u (MvPolynomial.aeval lin g) =
        MvPolynomial.eval (fun i => MvPolynomial.eval u (lin i)) g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X g i ih => simp [map_mul, MvPolynomial.eval_X, ih]
  change MvPolynomial.eval u (MvPolynomial.aeval lin p.1) = f (applyAff L u) j
  rw [heval_aeval p.1]
  have hcomp : (fun i => MvPolynomial.eval u (lin i)) = applyAff L u := by
    ext i
    simp [lin, applyAff_apply]
  rw [hcomp]
  exact hp (applyAff L u)

/-! #### `AC[⊕]` Circuit Affine-Input Compression -/

/-- Helper: given a `ZMod 2`-valued affine form `(coeff, const)` on `Fin r`, append a single `XOR`
gate to a program `p` (having a `true` constant wire `wTrue`) computing `coeff · u + const`. -/
private def appendAffineGate {r k : ℕ} (p : Cslib.Circuits.Program ACPlusSignature r k)
    (wTrue : Cslib.Circuits.Wire r k) (coeff : Fin r → ZMod 2) (const : ZMod 2) :
    Cslib.Circuits.Program ACPlusSignature r (k + 1) :=
  let active : List (Cslib.Circuits.Wire r k) :=
    (List.finRange r |>.filter (fun j => coeff j = 1) |>.map Cslib.Circuits.Wire.input) ++
    (if const = 1 then [wTrue] else [])
  p.gate ⟨.gate active.length, fun i => active.get i⟩

private theorem sum_fin_list_get {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → β) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl _ =>
    change ∑ i : Fin (tl.length + 1), f ((a :: tl).get i) = _
    rw [List.map_cons, List.sum_cons, Fin.sum_univ_succ]
    simp

private theorem list_sum_eq_finset_sum {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (l : List α) (hl : l.Nodup) (f : α → β) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hl.1), ih hl.2]

private theorem line_eval_acPlus_not {m k : ℕ} (wires : Fin 1 → Cslib.Circuits.Wire m k)
    (xb : Fin m → Bool) (prev : Fin k → Bool) :
    (⟨.ac .not, wires⟩ : Cslib.Circuits.Line ACPlusSignature m k).eval acPlusInterpretation
      xb prev = !(Cslib.Circuits.Wire.elim xb prev (wires 0)) := rfl

private theorem line_eval_acPlus_and {m k a : ℕ} (wires : Fin a → Cslib.Circuits.Wire m k)
    (xb : Fin m → Bool) (prev : Fin k → Bool) :
    (⟨.ac (.and a), wires⟩ : Cslib.Circuits.Line ACPlusSignature m k).eval acPlusInterpretation
      xb prev = decide (∀ j : Fin a, Cslib.Circuits.Wire.elim xb prev (wires j) = true) := rfl

private theorem line_eval_acPlus_or {m k a : ℕ} (wires : Fin a → Cslib.Circuits.Wire m k)
    (xb : Fin m → Bool) (prev : Fin k → Bool) :
    (⟨.ac (.or a), wires⟩ : Cslib.Circuits.Line ACPlusSignature m k).eval acPlusInterpretation
      xb prev = decide (∃ j : Fin a, Cslib.Circuits.Wire.elim xb prev (wires j) = true) := rfl

private theorem line_eval_acPlus_xor {m k a : ℕ} (wires : Fin a → Cslib.Circuits.Wire m k)
    (xb : Fin m → Bool) (prev : Fin k → Bool) :
    (⟨.gate a, wires⟩ : Cslib.Circuits.Line ACPlusSignature m k).eval acPlusInterpretation
      xb prev =
      Cslib.Circuits.Boolean.modGate 2 a (fun j => Cslib.Circuits.Wire.elim xb prev (wires j)) :=
  rfl

private theorem parity_zmod2_iff {a : ℕ} (bs : Fin a → Bool) :
    Cslib.Circuits.Boolean.modGate 2 a bs =
      boolEquivZMod2.symm (∑ j : Fin a, boolEquivZMod2 (bs j)) := by
  have hsum : (∑ j : Fin a, boolEquivZMod2 (bs j)) =
      (((Finset.univ.filter fun j : Fin a => bs j = true).card : ℕ) : ZMod 2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases bs j <;> simp [boolEquivZMod2_true, boolEquivZMod2_false]
  rw [hsum, Cslib.Circuits.Boolean.modGate, boolEquivZMod2_symm_eq_decide]
  have hmod : (((Finset.univ.filter fun j : Fin a => bs j = true).card : ℕ) : ZMod 2) = 1 ↔
      (Finset.univ.filter fun j : Fin a => bs j = true).card % 2 ≠ 0 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    have hlt := Nat.mod_lt (Finset.univ.filter fun j : Fin a => bs j = true).card
      (by decide : 0 < 2)
    constructor
    · intro h; simp [Nat.ModEq] at h; omega
    · intro h; simp [Nat.ModEq]; omega
  exact decide_eq_decide.mpr hmod.symm

private theorem eval_appendAffineGate_last {r k : ℕ}
    (p : Cslib.Circuits.Program ACPlusSignature r k) (wTrue : Cslib.Circuits.Wire r k)
    (hwTrue : ∀ xb : Fin r → Bool, p.trace acPlusInterpretation xb wTrue = true)
    (coeff : Fin r → ZMod 2) (const : ZMod 2) (u : Fin r → ZMod 2) :
    (appendAffineGate p wTrue coeff const).eval acPlusInterpretation
      ((bitStringEquivF2 r).symm u) (Fin.last k) =
      boolEquivZMod2.symm ((∑ j : Fin r, coeff j * u j) + const) := by
  rw [appendAffineGate, Cslib.Circuits.Program.eval_gate_last, line_eval_acPlus_xor,
    parity_zmod2_iff]
  congr 1
  set xb := (bitStringEquivF2 r).symm u
  let active1 : List (Cslib.Circuits.Wire r k) :=
    (List.finRange r |>.filter (fun j => coeff j = 1) |>.map Cslib.Circuits.Wire.input)
  let active2 : List (Cslib.Circuits.Wire r k) := if const = 1 then [wTrue] else []
  change (∑ i : Fin (active1 ++ active2).length,
      boolEquivZMod2 (p.trace acPlusInterpretation xb ((active1 ++ active2).get i))) =
    (∑ j : Fin r, coeff j * u j) + const
  rw [sum_fin_list_get (active1 ++ active2)
      (fun w => boolEquivZMod2 (p.trace acPlusInterpretation xb w)),
    List.map_append, List.sum_append]
  congr 1
  · simp only [active1, List.map_map, Function.comp_def, Cslib.Circuits.Program.trace_input]
    have hxb : ∀ j : Fin r, boolEquivZMod2 (xb j) = u j := fun j => by
      dsimp only [xb]
      rw [bitStringEquivF2_symm_apply, Equiv.apply_symm_apply]
    have hfilt : ((List.finRange r).filter (fun j => coeff j = 1)).map
        (fun j => boolEquivZMod2 (xb j)) =
        ((List.finRange r).filter (fun j => coeff j = 1)).map u := by
      congr 1; funext j; exact hxb j
    rw [hfilt]
    have hsum_list : (((List.finRange r).filter (fun j => coeff j = 1)).map u).sum =
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => coeff j = 1), u j := by
      rw [list_sum_eq_finset_sum _ (List.Nodup.filter _ (List.nodup_finRange r))]
      congr 1; ext j; simp
    rw [hsum_list, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases zmod2_eq_zero_or_one (coeff j) with h0 | h1
    · simp [h0]
    · simp [h1]
  · rcases zmod2_eq_zero_or_one const with h0 | h1
    · simp [active2, h0]
    · simp [active2, h1, hwTrue xb, boolEquivZMod2_true]

/-- Subset-basis reduction for systems of affine equations over `𝔽_2^r`: if a set of affine forms
`{A_j · u + b_j = target}` is satisfiable, then at most `r` of them suffice to cut out the exact
same solution set. -/
private theorem exists_subfamily_affine_iff {r a : ℕ}
    (coeff : Fin a → Fin r → ZMod 2) (const : Fin a → ZMod 2) (target : ZMod 2)
    (hsat : ∃ u₀ : Fin r → ZMod 2, ∀ j : Fin a, (∑ c, coeff j c * u₀ c) + const j = target) :
    ∃ I : Finset (Fin a), I.card ≤ r ∧
      ∀ u : Fin r → ZMod 2,
        (∀ j : Fin a, (∑ c, coeff j c * u c) + const j = target) ↔
        (∀ j ∈ I, (∑ c, coeff j c * u c) + const j = target) := by
  classical
  obtain ⟨u₀, hu₀⟩ := hsat
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ :=
    exists_linearIndependent (ZMod 2) (Set.range coeff)
  choose idx hidx using fun v : S => hS_sub v.2
  let I : Finset (Fin a) := (Set.Finite.toFinset (Set.toFinite S)).attach.image
    fun v => idx ⟨v.1, (Set.Finite.mem_toFinset _).mp v.2⟩
  have hI_card : I.card ≤ r := by
    have hcard_S : Fintype.card S ≤ r := by
      have h1 := hS_li.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using h1
    calc I.card ≤ (Set.Finite.toFinset (Set.toFinite S)).attach.card := Finset.card_image_le
      _ = (Set.Finite.toFinset (Set.toFinite S)).card := Finset.card_attach
      _ = Fintype.card S := Set.Finite.card_toFinset _
      _ ≤ r := hcard_S
  refine ⟨I, hI_card, fun u => ⟨fun h j _ => h j, fun hI j => ?_⟩⟩
  have hdiff : ∀ w : Fin r → ZMod 2,
      w ∈ Submodule.span (ZMod 2) S → ∑ c : Fin r, w c * (u c - u₀ c) = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by simp [add_mul, Finset.sum_add_distrib, hx, hy])
      (fun s x _ hx => by simp [mul_assoc, ← Finset.mul_sum, hx]) hw
    intro v hv
    have hj_mem : idx ⟨v, hv⟩ ∈ I := Finset.mem_image.mpr
      ⟨⟨v, (Set.Finite.mem_toFinset _).mpr hv⟩, Finset.mem_attach _ _, rfl⟩
    have hveq : v = coeff (idx ⟨v, hv⟩) := (hidx ⟨v, hv⟩).symm
    rw [hveq]
    have h1 := hI (idx ⟨v, hv⟩) hj_mem
    have h0 := hu₀ (idx ⟨v, hv⟩)
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h2 : ∑ c, coeff (idx ⟨v, hv⟩) c * u c = ∑ c, coeff (idx ⟨v, hv⟩) c * u₀ c :=
      add_right_cancel (h1.trans h0.symm)
    rw [h2, sub_self]
  have hmem : coeff j ∈ Submodule.span (ZMod 2) S := by
    rw [hS_span]
    exact Submodule.subset_span ⟨j, rfl⟩
  have h0 := hdiff (coeff j) hmem
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h0
  rw [h0]
  exact hu₀ j

/-- Program-level affine input compression: simulate any `k`-gate `AC[⊕]` program `p` on `m` inputs
composed with an affine map `L : 𝔽_2^r → 𝔽_2^m` using at most `2 + (r + 1) * k` gates. -/
private theorem exists_acPlus_program_comp_affine {r m : ℕ} (L : AffMap r m) :
    ∀ {k : ℕ} (p : Cslib.Circuits.Program ACPlusSignature m k),
      ∃ (k' : ℕ) (p' : Cslib.Circuits.Program ACPlusSignature r k')
        (wTrue wFalse : Cslib.Circuits.Wire r k')
        (sim : Fin k → Cslib.Circuits.Wire r k'),
        k' ≤ 2 + (r + 1) * k ∧
        (∀ xb, p'.trace acPlusInterpretation xb wTrue = true) ∧
        (∀ xb, p'.trace acPlusInterpretation xb wFalse = false) ∧
        (∀ (u : Fin r → ZMod 2) (g : Fin k),
          p'.trace acPlusInterpretation ((bitStringEquivF2 r).symm u) (sim g) =
            p.eval acPlusInterpretation ((bitStringEquivF2 m).symm (applyAff L u)) g)
  | 0, .empty => by
    let pEmpty : Cslib.Circuits.Program ACPlusSignature r 0 := .empty
    let p0 : Cslib.Circuits.Program ACPlusSignature r 2 :=
      (pEmpty.gate ⟨.ac (.and 0), Fin.elim0⟩).gate ⟨.ac (.or 0), Fin.elim0⟩
    refine ⟨2, p0, .gate 0, .gate 1, Fin.elim0, by omega, ?_, ?_, fun _ g => g.elim0⟩
    · intro xb
      change (p0.eval acPlusInterpretation xb) (Fin.castSucc (Fin.last 0)) = true
      rw [Cslib.Circuits.Program.eval_gate_castSucc, Cslib.Circuits.Program.eval_gate_last]
      rfl
    · intro xb
      change (p0.eval acPlusInterpretation xb) (Fin.last 1) = false
      rw [Cslib.Circuits.Program.eval_gate_last]
      rfl
  | k + 1, .gate p line => by
    classical
    obtain ⟨k', p', wTrue, wFalse, sim, hk', hwTrue, hwFalse, hsim⟩ :=
      exists_acPlus_program_comp_affine L p
    have hmul_step : (r + 1) * (k + 1) = (r + 1) * k + (r + 1) := Nat.mul_succ (r + 1) k
    have hbuild_affs : ∀ (t : ℕ) (coeffs : Fin t → Fin r → ZMod 2) (consts : Fin t → ZMod 2),
        ∃ (p'' : Cslib.Circuits.Program ACPlusSignature r (k' + t))
          (affWires : Fin t → Cslib.Circuits.Wire r (k' + t)),
          (∀ xb (w : Cslib.Circuits.Wire r k'),
            p''.trace acPlusInterpretation xb (w.castAdd t) =
              p'.trace acPlusInterpretation xb w) ∧
          (∀ (u : Fin r → ZMod 2) (j : Fin t),
            p''.trace acPlusInterpretation ((bitStringEquivF2 r).symm u) (affWires j) =
              boolEquivZMod2.symm ((∑ c, coeffs j c * u c) + consts j)) := by
      intro t
      induction t with
      | zero =>
        intro _ _
        refine ⟨p', Fin.elim0, fun _ w => by cases w <;> rfl, fun _ j => j.elim0⟩
      | succ t ih =>
        intro coeffs consts
        obtain ⟨p₁, ws₁, hp₁, hws₁⟩ := ih (fun j => coeffs j.castSucc) (fun j => consts j.castSucc)
        let wT₁ := wTrue.castAdd t
        have hwT₁ : ∀ xb, p₁.trace acPlusInterpretation xb wT₁ = true := fun xb =>
          (hp₁ xb wTrue).trans (hwTrue xb)
        let p₂ := appendAffineGate p₁ wT₁ (coeffs (Fin.last t)) (consts (Fin.last t))
        refine ⟨p₂, Fin.lastCases (.gate (Fin.last (k' + t))) (fun j => (ws₁ j).castSucc), ?_, ?_⟩
        · intro xb w
          have hcast : w.castAdd (t + 1) = (w.castAdd t).castSucc := by cases w <;> rfl
          dsimp only [p₂, appendAffineGate]
          rw [hcast, Cslib.Circuits.Program.trace_gate_castSucc]
          exact hp₁ xb w
        · intro u j
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [Fin.lastCases_last, Cslib.Circuits.Program.trace,
              Cslib.Circuits.Wire.elim_gate]
            exact eval_appendAffineGate_last p₁ wT₁ hwT₁ _ _ u
          · dsimp only [p₂, appendAffineGate]
            simp only [Fin.lastCases_castSucc, Cslib.Circuits.Program.trace_gate_castSucc]
            exact hws₁ u j'
    rcases line with ⟨op, wires⟩
    cases op with
    | ac op' =>
      cases op' with
      | not =>
        cases hw0 : wires 0 with
        | gate g =>
          let p₂ := p'.gate ⟨.ac .not, fun _ => sim g⟩
          refine ⟨k' + 1, p₂, wTrue.castSucc, wFalse.castSucc,
            Fin.lastCases (.gate (Fin.last k')) (fun j => (sim j).castSucc), by omega,
            fun xb => by simpa [p₂] using hwTrue xb,
            fun xb => by simpa [p₂] using hwFalse xb, fun u j => ?_⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [Fin.lastCases_last, Cslib.Circuits.Program.trace,
              Cslib.Circuits.Wire.elim_gate, p₂, Cslib.Circuits.Program.eval_gate_last,
              line_eval_acPlus_not, hw0]
            exact congrArg (!·) (hsim u g)
          · simp only [Fin.lastCases_castSucc, p₂, Cslib.Circuits.Program.trace_gate_castSucc,
              Cslib.Circuits.Program.eval_gate_castSucc]
            exact hsim u j'
        | input i =>
          let p₂ := appendAffineGate p' wTrue (L.1 i) (L.2 i + 1)
          refine ⟨k' + 1, p₂, wTrue.castSucc, wFalse.castSucc,
            Fin.lastCases (.gate (Fin.last k')) (fun j => (sim j).castSucc), by omega,
            fun xb => by simpa [p₂, appendAffineGate] using hwTrue xb,
            fun xb => by simpa [p₂, appendAffineGate] using hwFalse xb, fun u j => ?_⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [Fin.lastCases_last, Cslib.Circuits.Program.trace,
              Cslib.Circuits.Wire.elim_gate, Cslib.Circuits.Program.eval_gate_last,
              line_eval_acPlus_not, hw0, Cslib.Circuits.Wire.elim_input]
            change (appendAffineGate p' wTrue (L.1 i) (L.2 i + 1)).eval acPlusInterpretation
              ((bitStringEquivF2 r).symm u) (Fin.last k') = _
            rw [eval_appendAffineGate_last p' wTrue hwTrue]
            have hneg : ∀ z : ZMod 2, boolEquivZMod2.symm (z + 1) = !(boolEquivZMod2.symm z) := by
              intro z
              rcases zmod2_eq_zero_or_one z with rfl | rfl
              · simp [boolEquivZMod2_symm_zero, boolEquivZMod2_symm_one]
              · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
                rw [h11, boolEquivZMod2_symm_zero, boolEquivZMod2_symm_one]; rfl
            rw [← add_assoc, hneg, bitStringEquivF2_symm_apply, applyAff_apply]
          · simp only [Fin.lastCases_castSucc, p₂, appendAffineGate,
              Cslib.Circuits.Program.trace_gate_castSucc, Cslib.Circuits.Program.eval_gate_castSucc]
            exact hsim u j'
      | and a =>
        let inIdx : Finset (Fin a) := Finset.univ.filter fun j =>
          match wires j with | .input _ => true | .gate _ => false
        let gtIdx : Finset (Fin a) := Finset.univ.filter fun j =>
          match wires j with | .input _ => false | .gate _ => true
        let inList := inIdx.toList
        let gtList := gtIdx.toList
        let coeffIn : Fin inList.length → Fin r → ZMod 2 := fun j =>
          match wires (inList.get j) with
          | .input i => L.1 i
          | .gate _ => 0
        let constIn : Fin inList.length → ZMod 2 := fun j =>
          match wires (inList.get j) with
          | .input i => L.2 i
          | .gate _ => 1
        have hin_val : ∀ (u : Fin r → ZMod 2) (j : Fin inList.length),
            boolEquivZMod2.symm ((∑ c, coeffIn j c * u c) + constIn j) =
              Cslib.Circuits.Wire.elim ((bitStringEquivF2 m).symm (applyAff L u))
                (p.eval acPlusInterpretation ((bitStringEquivF2 m).symm (applyAff L u)))
                (wires (inList.get j)) := by
          intro u j
          have hj_mem : inList.get j ∈ inIdx := Finset.mem_toList.mp (List.get_mem _ _)
          have hmatch := (Finset.mem_filter.mp hj_mem).2
          dsimp only [coeffIn, constIn]
          cases hw : wires (inList.get j) with
          | input i =>
            simp [applyAff_apply, bitStringEquivF2_symm_apply]
          | gate g =>
            rw [hw] at hmatch
            exact Bool.noConfusion hmatch
        by_cases hsat : ∃ u₀ : Fin r → ZMod 2,
            ∀ j : Fin inList.length, (∑ c, coeffIn j c * u₀ c) + constIn j = 1
        · obtain ⟨I, hI_card, hI_iff⟩ := exists_subfamily_affine_iff coeffIn constIn 1 hsat
          let Ilist := I.toList
          have hI_len : Ilist.length ≤ r := by simpa [Ilist] using hI_card
          obtain ⟨p₁, affW, hp₁, haffW⟩ := hbuild_affs Ilist.length
            (fun s => coeffIn (Ilist.get s)) (fun s => constIn (Ilist.get s))
          let gtWires : List (Cslib.Circuits.Wire r (k' + Ilist.length)) :=
            gtList.map fun j =>
              match wires j with
              | .gate g => (sim g).castAdd Ilist.length
              | .input _ => wTrue.castAdd Ilist.length
          let allWires := gtWires ++ (List.finRange Ilist.length).map affW
          let p₂ := p₁.gate ⟨.ac (.and allWires.length), fun i => allWires.get i⟩
          refine ⟨k' + Ilist.length + 1, p₂, (wTrue.castAdd Ilist.length).castSucc,
            (wFalse.castAdd Ilist.length).castSucc,
            Fin.lastCases (.gate (Fin.last (k' + Ilist.length)))
              (fun g => ((sim g).castAdd Ilist.length).castSucc),
            by omega,
            fun xb => by
              simp only [p₂, Cslib.Circuits.Program.trace_gate_castSucc]
              exact (hp₁ xb wTrue).trans (hwTrue xb),
            fun xb => by
              simp only [p₂, Cslib.Circuits.Program.trace_gate_castSucc]
              exact (hp₁ xb wFalse).trans (hwFalse xb),
            fun u g => ?_⟩
          refine Fin.lastCases ?_ (fun g' => ?_) g
          · simp only [Fin.lastCases_last, Cslib.Circuits.Program.trace,
              Cslib.Circuits.Wire.elim_gate, p₂, Cslib.Circuits.Program.eval_gate_last,
              line_eval_acPlus_and, decide_eq_decide]
            set xb := (bitStringEquivF2 r).symm u
            constructor
            · intro hall j
              cases hw : wires j with
              | gate g' =>
                have hj_gt : j ∈ gtList :=
                  Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hw]⟩)
                have hw_in : (sim g').castAdd Ilist.length ∈ allWires :=
                  List.mem_append_left _ (List.mem_map.mpr ⟨j, hj_gt, by simp [hw]⟩)
                obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hw_in
                have hval := hall idx
                rw [hidx] at hval
                exact (hsim u g').symm.trans ((hp₁ xb (sim g')).symm.trans hval)
              | input i =>
                have hj_in : j ∈ inList :=
                  Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hw]⟩)
                obtain ⟨jidx, hjidx⟩ := List.mem_iff_get.mp hj_in
                have hI_all : ∀ s ∈ I, (∑ c, coeffIn s c * u c) + constIn s = 1 := by
                  intro s hs
                  obtain ⟨sidx, hsidx⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hs)
                  have hw_in : affW sidx ∈ allWires :=
                    List.mem_append_right _ (List.mem_map.mpr ⟨sidx, List.mem_finRange sidx, rfl⟩)
                  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hw_in
                  have hval := hall idx
                  rw [hidx] at hval
                  change p₁.trace acPlusInterpretation xb (affW sidx) = true at hval
                  rw [haffW u sidx] at hval
                  rw [← hsidx]
                  exact (boolEquivZMod2_symm_eq_true_iff _).mp hval
                have h1 := (hI_iff u).mpr hI_all jidx
                have h2 := hin_val u jidx
                rw [hjidx, hw] at h2
                rw [← h2, h1, boolEquivZMod2_symm_one]
            · intro hall idx
              have hmem := List.get_mem allWires idx
              rcases List.mem_append.mp hmem with h1 | h2
              · obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp h1
                rw [← hjeq]
                have hmatch := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
                cases hw : wires j with
                | gate g' =>
                  simp only
                  change p₁.trace acPlusInterpretation xb ((sim g').castAdd Ilist.length) = true
                  rw [hp₁ xb (sim g'), hsim u g']
                  simpa [hw] using hall j
                | input i => simp [hw] at hmatch
              · obtain ⟨sidx, _, hseq⟩ := List.mem_map.mp h2
                rw [← hseq]
                change p₁.trace acPlusInterpretation xb (affW sidx) = true
                rw [haffW u sidx]
                have hval := hin_val u (Ilist.get sidx)
                rw [hval]
                exact hall (inList.get (Ilist.get sidx))
          · simp only [Fin.lastCases_castSucc, p₂, Cslib.Circuits.Program.trace_gate_castSucc,
              Cslib.Circuits.Program.eval_gate_castSucc]
            exact (hp₁ _ (sim g')).trans (hsim u g')
        · let p₂ := p'.gate ⟨.ac (.and 1), fun _ => wFalse⟩
          refine ⟨k' + 1, p₂, wTrue.castSucc, wFalse.castSucc,
            Fin.lastCases (.gate (Fin.last k')) (fun g => (sim g).castSucc), by omega,
            fun xb => by simpa [p₂] using hwTrue xb,
            fun xb => by simpa [p₂] using hwFalse xb, fun u g => ?_⟩
          refine Fin.lastCases ?_ (fun g' => ?_) g
          · simp only [Fin.lastCases_last, Cslib.Circuits.Program.trace,
              Cslib.Circuits.Wire.elim_gate, p₂, Cslib.Circuits.Program.eval_gate_last,
              line_eval_acPlus_and, decide_eq_decide]
            push Not at hsat
            obtain ⟨jidx, hj⟩ := hsat u
            have hfalse : Cslib.Circuits.Wire.elim ((bitStringEquivF2 m).symm (applyAff L u))
                (p.eval acPlusInterpretation ((bitStringEquivF2 m).symm (applyAff L u)))
                (wires (inList.get jidx)) = false := by
              rw [← hin_val u jidx]
              exact (boolEquivZMod2_symm_eq_false_iff _).mpr hj
            constructor
            · intro h
              have h0 : p'.trace acPlusInterpretation ((bitStringEquivF2 r).symm u) wFalse = true :=
                h 0
              rw [hwFalse] at h0
              exact Bool.noConfusion h0
            · intro hall
              have h0 := hall (inList.get jidx)
              rw [hfalse] at h0
              exact Bool.noConfusion h0
          · simp only [Fin.lastCases_castSucc, p₂, Cslib.Circuits.Program.trace_gate_castSucc,
              Cslib.Circuits.Program.eval_gate_castSucc]
            exact hsim u g'
      | or a =>
        let inIdx : Finset (Fin a) := Finset.univ.filter fun j =>
          match wires j with | .input _ => true | .gate _ => false
        let gtIdx : Finset (Fin a) := Finset.univ.filter fun j =>
          match wires j with | .input _ => false | .gate _ => true
        let inList := inIdx.toList
        let gtList := gtIdx.toList
        let coeffIn : Fin inList.length → Fin r → ZMod 2 := fun j =>
          match wires (inList.get j) with
          | .input i => L.1 i
          | .gate _ => 0
        let constIn : Fin inList.length → ZMod 2 := fun j =>
          match wires (inList.get j) with
          | .input i => L.2 i
          | .gate _ => 0
        have hin_val : ∀ (u : Fin r → ZMod 2) (j : Fin inList.length),
            boolEquivZMod2.symm ((∑ c, coeffIn j c * u c) + constIn j) =
              Cslib.Circuits.Wire.elim ((bitStringEquivF2 m).symm (applyAff L u))
                (p.eval acPlusInterpretation ((bitStringEquivF2 m).symm (applyAff L u)))
                (wires (inList.get j)) := by
          intro u j
          have hj_mem : inList.get j ∈ inIdx := Finset.mem_toList.mp (List.get_mem _ _)
          have hmatch := (Finset.mem_filter.mp hj_mem).2
          dsimp only [coeffIn, constIn]
          cases hw : wires (inList.get j) with
          | input i => simp [applyAff_apply, bitStringEquivF2_symm_apply]
          | gate g =>
            rw [hw] at hmatch
            exact Bool.noConfusion hmatch
        by_cases hsat : ∃ u₀ : Fin r → ZMod 2,
            ∀ j : Fin inList.length, (∑ c, coeffIn j c * u₀ c) + constIn j = 0
        · obtain ⟨I, hI_card, hI_iff⟩ := exists_subfamily_affine_iff coeffIn constIn 0 hsat
          let Ilist := I.toList
          have hI_len : Ilist.length ≤ r := by simpa [Ilist] using hI_card
          obtain ⟨p₁, affW, hp₁, haffW⟩ := hbuild_affs Ilist.length
            (fun s => coeffIn (Ilist.get s)) (fun s => constIn (Ilist.get s))
          let gtWires : List (Cslib.Circuits.Wire r (k' + Ilist.length)) :=
            gtList.map fun j =>
              match wires j with
              | .gate g => (sim g).castAdd Ilist.length
              | .input _ => wFalse.castAdd Ilist.length
          let allWires := gtWires ++ (List.finRange Ilist.length).map affW
          let p₂ := p₁.gate ⟨.ac (.or allWires.length), fun i => allWires.get i⟩
          refine ⟨k' + Ilist.length + 1, p₂, (wTrue.castAdd Ilist.length).castSucc,
            (wFalse.castAdd Ilist.length).castSucc,
            Fin.lastCases (.gate (Fin.last (k' + Ilist.length)))
              (fun g => ((sim g).castAdd Ilist.length).castSucc),
            by omega,
            fun xb => by
              simp only [p₂, Cslib.Circuits.Program.trace_gate_castSucc]
              exact (hp₁ xb wTrue).trans (hwTrue xb),
            fun xb => by
              simp only [p₂, Cslib.Circuits.Program.trace_gate_castSucc]
              exact (hp₁ xb wFalse).trans (hwFalse xb),
            fun u g => ?_⟩
          refine Fin.lastCases ?_ (fun g' => ?_) g
          · simp only [Fin.lastCases_last, Cslib.Circuits.Program.trace,
              Cslib.Circuits.Wire.elim_gate, p₂, Cslib.Circuits.Program.eval_gate_last,
              line_eval_acPlus_or, decide_eq_decide]
            set xb := (bitStringEquivF2 r).symm u
            constructor
            · rintro ⟨idx, hidx⟩
              have hmem := List.get_mem allWires idx
              rcases List.mem_append.mp hmem with h1 | h2
              · obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp h1
                rw [← hjeq] at hidx
                have hmatch := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
                cases hw : wires j with
                | gate g' =>
                  simp only [hw] at hidx
                  refine ⟨j, ?_⟩
                  rw [hw]
                  exact (hsim u g').symm.trans ((hp₁ xb (sim g')).symm.trans hidx)
                | input i => simp [hw] at hmatch
              · obtain ⟨sidx, _, hseq⟩ := List.mem_map.mp h2
                rw [← hseq] at hidx
                change p₁.trace acPlusInterpretation xb (affW sidx) = true at hidx
                rw [haffW u sidx] at hidx
                refine ⟨inList.get (Ilist.get sidx), ?_⟩
                rw [← hin_val u (Ilist.get sidx)]
                exact hidx
            · rintro ⟨j, hj⟩
              cases hw : wires j with
              | gate g' =>
                have hj_gt : j ∈ gtList :=
                  Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hw]⟩)
                have hw_in : (sim g').castAdd Ilist.length ∈ allWires :=
                  List.mem_append_left _ (List.mem_map.mpr ⟨j, hj_gt, by simp [hw]⟩)
                obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hw_in
                refine ⟨idx, ?_⟩
                rw [hidx]
                change p₁.trace acPlusInterpretation xb ((sim g').castAdd Ilist.length) = true
                rw [hp₁ xb (sim g'), hsim u g']
                simpa [hw] using hj
              | input i =>
                have hj_in : j ∈ inList :=
                  Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hw]⟩)
                obtain ⟨jidx, hjidx⟩ := List.mem_iff_get.mp hj_in
                have hne0 : (∑ c, coeffIn jidx c * u c) + constIn jidx ≠ 0 := by
                  have h1 := hin_val u jidx
                  rw [hjidx, hw] at h1
                  have h2 : boolEquivZMod2.symm ((∑ c, coeffIn jidx c * u c) + constIn jidx) =
                    true :=
                    h1.trans (by simpa [hw] using hj)
                  intro h0
                  rw [h0, boolEquivZMod2_symm_zero] at h2
                  exact Bool.noConfusion h2
                have hexI : ∃ s ∈ I, (∑ c, coeffIn s c * u c) + constIn s ≠ 0 := by
                  by_contra hall
                  push Not at hall
                  exact hne0 ((hI_iff u).mpr hall jidx)
                obtain ⟨s, hsI, hsne⟩ := hexI
                obtain ⟨sidx, hsidx⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hsI)
                have hw_in : affW sidx ∈ allWires :=
                  List.mem_append_right _ (List.mem_map.mpr ⟨sidx, List.mem_finRange sidx, rfl⟩)
                obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hw_in
                refine ⟨idx, ?_⟩
                rw [hidx]
                change p₁.trace acPlusInterpretation xb (affW sidx) = true
                rw [haffW u sidx, hsidx]
                have h1 : (∑ c, coeffIn s c * u c) + constIn s = 1 :=
                  (zmod2_eq_zero_or_one _).resolve_left hsne
                rw [h1, boolEquivZMod2_symm_one]
          · simp only [Fin.lastCases_castSucc, p₂, Cslib.Circuits.Program.trace_gate_castSucc,
              Cslib.Circuits.Program.eval_gate_castSucc]
            exact (hp₁ _ (sim g')).trans (hsim u g')
        · let p₂ := p'.gate ⟨.ac (.or 1), fun _ => wTrue⟩
          refine ⟨k' + 1, p₂, wTrue.castSucc, wFalse.castSucc,
            Fin.lastCases (.gate (Fin.last k')) (fun g => (sim g).castSucc), by omega,
            fun xb => by simpa [p₂] using hwTrue xb,
            fun xb => by simpa [p₂] using hwFalse xb, fun u g => ?_⟩
          refine Fin.lastCases ?_ (fun g' => ?_) g
          · simp only [Fin.lastCases_last, Cslib.Circuits.Program.trace,
              Cslib.Circuits.Wire.elim_gate, p₂, Cslib.Circuits.Program.eval_gate_last,
              line_eval_acPlus_or, decide_eq_decide]
            push Not at hsat
            obtain ⟨jidx, hj⟩ := hsat u
            have htrue : Cslib.Circuits.Wire.elim ((bitStringEquivF2 m).symm (applyAff L u))
                (p.eval acPlusInterpretation ((bitStringEquivF2 m).symm (applyAff L u)))
                (wires (inList.get jidx)) = true := by
              rw [← hin_val u jidx]
              have h1 : (∑ c, coeffIn jidx c * u c) + constIn jidx = 1 :=
                (zmod2_eq_zero_or_one _).resolve_left hj
              rw [h1, boolEquivZMod2_symm_one]
            constructor
            · intro _; exact ⟨inList.get jidx, htrue⟩
            · intro _; exact ⟨0, hwTrue _⟩
          · simp only [Fin.lastCases_castSucc, p₂, Cslib.Circuits.Program.trace_gate_castSucc,
              Cslib.Circuits.Program.eval_gate_castSucc]
            exact hsim u g'
    | gate a =>
      let coeff : Fin r → ZMod 2 := fun c =>
        ∑ j : Fin a, match wires j with | .input i => L.1 i c | .gate _ => 0
      let const : ZMod 2 :=
        ∑ j : Fin a, match wires j with | .input i => L.2 i | .gate _ => 0
      let gateWires : List (Cslib.Circuits.Wire r k') :=
        (List.finRange a).filterMap fun j =>
          match wires j with | .gate g => some (sim g) | .input _ => none
      let affWires : List (Cslib.Circuits.Wire r k') :=
        ((List.finRange r).filter (fun c => coeff c = 1) |>.map Cslib.Circuits.Wire.input) ++
        (if const = 1 then [wTrue] else [])
      let allWires := gateWires ++ affWires
      let p₂ := p'.gate ⟨.gate allWires.length, fun i => allWires.get i⟩
      refine ⟨k' + 1, p₂, wTrue.castSucc, wFalse.castSucc,
        Fin.lastCases (.gate (Fin.last k')) (fun g => (sim g).castSucc), by omega,
        fun xb => by simpa [p₂] using hwTrue xb,
        fun xb => by simpa [p₂] using hwFalse xb, fun u g => ?_⟩
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · simp only [Fin.lastCases_last, Cslib.Circuits.Program.trace,
          Cslib.Circuits.Wire.elim_gate, p₂, Cslib.Circuits.Program.eval_gate_last,
          line_eval_acPlus_xor]
        rw [parity_zmod2_iff, parity_zmod2_iff]
        congr 1
        set xb := (bitStringEquivF2 r).symm u
        change (∑ i : Fin allWires.length,
            boolEquivZMod2 (p'.trace acPlusInterpretation xb (allWires.get i))) = _
        rw [sum_fin_list_get allWires
            (fun w => boolEquivZMod2 (p'.trace acPlusInterpretation xb w)),
          List.map_append, List.sum_append]
        have hgt_sum : (gateWires.map fun w =>
            boolEquivZMod2 (p'.trace acPlusInterpretation xb w)).sum =
            ∑ j : Fin a, match wires j with
              | .gate g' => boolEquivZMod2 (p.eval acPlusInterpretation
                  ((bitStringEquivF2 m).symm (applyAff L u)) g')
              | .input _ => 0 := by
          have hfm : ∀ l : List (Fin a),
              ((l.filterMap fun j => match wires j with
                | .gate g' => some (sim g') | .input _ => none).map
                (fun w => boolEquivZMod2 (p'.trace acPlusInterpretation xb w))).sum =
              (l.map fun j => match wires j with
                | .gate g' => boolEquivZMod2 (p.eval acPlusInterpretation
                    ((bitStringEquivF2 m).symm (applyAff L u)) g')
                | .input _ => 0).sum := by
            intro l
            induction l with
            | nil => simp
            | cons j js ih =>
              cases hw : wires j with
              | input i => simpa [hw] using ih
              | gate g' =>
                simp only [List.filterMap_cons, hw, List.map_cons, List.sum_cons, ih]
                rw [hsim u g']
          rw [hfm (List.finRange a)]
          rw [list_sum_eq_finset_sum _ (List.nodup_finRange a)]
          congr 1; ext j; simp
        have haff_sum : (affWires.map fun w =>
            boolEquivZMod2 (p'.trace acPlusInterpretation xb w)).sum =
            (∑ c : Fin r, coeff c * u c) + const := by
          simp only [affWires, List.map_append, List.sum_append]
          congr 1
          · simp only [List.map_map, Function.comp_def, Cslib.Circuits.Program.trace_input]
            have hxb : ∀ c : Fin r, boolEquivZMod2 (xb c) = u c := fun c => by
              dsimp only [xb]
              rw [bitStringEquivF2_symm_apply, Equiv.apply_symm_apply]
            have hfilt : ((List.finRange r).filter (fun c => coeff c = 1)).map
                (fun c => boolEquivZMod2 (xb c)) =
                ((List.finRange r).filter (fun c => coeff c = 1)).map u := by
              congr 1; funext c; exact hxb c
            rw [hfilt, list_sum_eq_finset_sum _ (List.Nodup.filter _ (List.nodup_finRange r))]
            have hset : ((List.finRange r).filter (fun c => coeff c = 1)).toFinset =
                Finset.univ.filter (fun c : Fin r => coeff c = 1) := by ext c; simp
            rw [hset, Finset.sum_filter]
            refine Finset.sum_congr rfl fun c _ => ?_
            rcases zmod2_eq_zero_or_one (coeff c) with h0 | h1
            · simp [h0]
            · simp [h1]
          · rcases zmod2_eq_zero_or_one const with h0 | h1
            · simp [h0]
            · simp [h1, hwTrue xb, boolEquivZMod2_true]
        rw [hgt_sum, haff_sum]
        have hin_sum : (∑ c : Fin r, coeff c * u c) + const =
            ∑ j : Fin a, match wires j with
              | .input i => applyAff L u i
              | .gate _ => 0 := by
          simp only [coeff, const, Finset.sum_mul]
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases wires j with
          | input i => simp [applyAff_apply]
          | gate g' => simp
        rw [hin_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases wires j with
        | input i =>
          simp only [zero_add, Cslib.Circuits.Wire.elim_input, bitStringEquivF2_symm_apply,
            Equiv.apply_symm_apply]
        | gate g' => simp
      · simp only [Fin.lastCases_castSucc, p₂, Cslib.Circuits.Program.trace_gate_castSucc,
          Cslib.Circuits.Program.eval_gate_castSucc]
        exact hsim u g'

/-- Precomposing a size-`≤ s` `AC[⊕]` circuit `C : 𝔽_2^m → 𝔽_2^n` with an affine map
`L : 𝔽_2^r → 𝔽_2^m` produces a map computed by an `AC[⊕]` circuit of size at most
`2 + (r + 1) * s + n` (used in `thm:dispCkts` and `thm:extrForSources`). -/
theorem isACPlusCircuitMap_comp_affine {r m n s : ℕ}
    {f : (Fin m → ZMod 2) → (Fin n → ZMod 2)} (hf : IsACPlusCircuitMap s f) (L : AffMap r m) :
    IsACPlusCircuitMap (2 + (r + 1) * s + n) (f ∘ applyAff L) := by
  obtain ⟨C, hCsize, hCeval⟩ := isACPlusCircuitMap_iff.mp hf
  obtain ⟨k', p', wTrue, _, sim, hk', hwTrue, _, hsim⟩ :=
    exists_acPlus_program_comp_affine L C.program
  have hbuild_out : ∀ (t : ℕ) (outs : Fin t → Cslib.Circuits.Wire m C.size),
      ∃ (d : ℕ) (p'' : Cslib.Circuits.Program ACPlusSignature r (k' + d))
        (outW : Fin t → Cslib.Circuits.Wire r (k' + d)),
        d ≤ t ∧
        (∀ xb (w : Cslib.Circuits.Wire r k'),
          p''.trace acPlusInterpretation xb (w.castAdd d) =
            p'.trace acPlusInterpretation xb w) ∧
        (∀ (u : Fin r → ZMod 2) (o : Fin t),
          p''.trace acPlusInterpretation ((bitStringEquivF2 r).symm u) (outW o) =
            C.program.trace acPlusInterpretation ((bitStringEquivF2 m).symm (applyAff L u))
              (outs o)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨0, p', Fin.elim0, le_rfl, fun _ w => by cases w <;> rfl, fun _ o => o.elim0⟩
    | succ t ih =>
      intro outs
      obtain ⟨d, p₁, outW₁, hd, hpres₁, hout₁⟩ := ih (fun o => outs o.castSucc)
      cases ho : outs (Fin.last t) with
      | gate g =>
        refine ⟨d, p₁, Fin.lastCases ((sim g).castAdd d) outW₁, by omega, hpres₁, fun u o => ?_⟩
        refine Fin.lastCases ?_ (fun o' => ?_) o
        · simp only [Fin.lastCases_last, ho, Cslib.Circuits.Program.trace,
            Cslib.Circuits.Wire.elim_gate]
          exact (hpres₁ _ (sim g)).trans (hsim u g)
        · simp only [Fin.lastCases_castSucc]
          exact hout₁ u o'
      | input i =>
        let wT₁ := wTrue.castAdd d
        have hwT₁ : ∀ xb, p₁.trace acPlusInterpretation xb wT₁ = true := fun xb =>
          (hpres₁ xb wTrue).trans (hwTrue xb)
        let p₂ := appendAffineGate p₁ wT₁ (L.1 i) (L.2 i)
        refine ⟨d + 1, p₂,
          Fin.lastCases (.gate (Fin.last (k' + d))) (fun o' => (outW₁ o').castSucc), by omega,
          fun xb w => ?_, fun u o => ?_⟩
        · have hcast : w.castAdd (d + 1) = (w.castAdd d).castSucc := by cases w <;> rfl
          dsimp only [p₂, appendAffineGate]
          rw [hcast, Cslib.Circuits.Program.trace_gate_castSucc]
          exact hpres₁ xb w
        · refine Fin.lastCases ?_ (fun o' => ?_) o
          · simp only [Fin.lastCases_last, ho, Cslib.Circuits.Program.trace,
              Cslib.Circuits.Wire.elim_gate, Cslib.Circuits.Wire.elim_input]
            rw [eval_appendAffineGate_last p₁ wT₁ hwT₁, bitStringEquivF2_symm_apply, applyAff_apply]
          · dsimp only [p₂, appendAffineGate]
            simp only [Fin.lastCases_castSucc, Cslib.Circuits.Program.trace_gate_castSucc]
            exact hout₁ u o'
  obtain ⟨d, p'', outW, hd, _, hout⟩ := hbuild_out n C.outputs
  rw [isACPlusCircuitMap_iff]
  refine ⟨⟨p'', outW⟩, ?_, fun u => ?_⟩
  · change k' + d ≤ 2 + (r + 1) * s + n
    have hmul : (r + 1) * C.size ≤ (r + 1) * s := Nat.mul_le_mul_left (r + 1) hCsize
    omega
  · change _ = f (applyAff L u)
    rw [← hCeval (applyAff L u)]
    congr 1
    funext o
    exact hout u o

end AffineComposition

end Papers.arxiv_2405_10277
