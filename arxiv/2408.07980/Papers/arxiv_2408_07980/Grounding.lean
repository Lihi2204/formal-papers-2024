module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Van Laer, Simon Vandevelde, Joost
   Vennekens, "Efficiently grounding FOL using bit vectors", arXiv:2408.07980,
   https://arxiv.org/abs/2408.07980. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Complexity
public import Papers.arxiv_2408_07980.BitVectorImpl

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Using Satisfying Sets for Grounding and Quantification Splitting

Formalizes Section 5 (`Using satisfying sets for grounding`, `main.tex:674-698`) of Van Laer,
Vandevelde, and Vennekens, "Efficiently grounding FOL using bit vectors" (`arXiv:2408.07980`).

## Main definitions

- `Papers.arxiv_2408_07980.groundInst`: ground instantiation $\psi[\vec{x}/\vec{d}]$ as a
  closed sentence in $L_1[[D]]$ (`main.tex:150-153`, `main.tex:680`).
- `Papers.arxiv_2408_07980.activeTuples`: enumerates the tuples whose bit is set in a bit vector.
- `Papers.arxiv_2408_07980.groundForallBv` and `Papers.arxiv_2408_07980.groundExistsBv`:
  bit-vector-driven guarded grounding $\bigwedge_{\vec{d} \in [\gamma :: \vec{x}]_{S_0}}
  \psi[\vec{x}/\vec{d}]$ and $\bigvee_{\vec{d} \in [\gamma :: \vec{x}]_{S_0}}
  \psi[\vec{x}/\vec{d}]$ (`main.tex:680-681`).
- `Papers.arxiv_2408_07980.slotLang`, `Papers.arxiv_2408_07980.substSlots`,
  `Papers.arxiv_2408_07980.substSlotsBool`, `Papers.arxiv_2408_07980.signConj`,
  `Papers.arxiv_2408_07980.bvSignConj`:
  capture-avoiding formula contexts with $m$ interpreted subformula slots, signed conjunctions,
  and their bitwise representations (`main.tex:683`).
- `Papers.arxiv_2408_07980.splitGroundForallBv` and
  `Papers.arxiv_2408_07980.splitGroundExistsBv`:
  end-to-end $2^m$-way quantification splitting + bit-vector grounding into $L_1[[D]]$.

## Main results

- `Papers.arxiv_2408_07980.isGroundingFor_groundForallBv` and
  `Papers.arxiv_2408_07980.isGroundingFor_groundExistsBv`:
  exact Model Expansion grounding equivalence for $\forall \vec{x},\; \gamma \Rightarrow \psi$ and
  $\exists \vec{x},\; \gamma \land \psi$ (`main.tex:680-681`).
- `Papers.arxiv_2408_07980.groundForallBv_isQF` and
  `Papers.arxiv_2408_07980.groundExistsBv_isQF`:
  groundings of quantifier-free bodies are quantifier-free (`main.tex:148`).
- `Papers.arxiv_2408_07980.satSet_signConj_partition`:
  the $2^m$ signed conjunctions partition the tuple domain.
- `Papers.arxiv_2408_07980.quantSplit_forall` and `Papers.arxiv_2408_07980.quantSplit_exists`:
  semantic soundness of $2^m$-way quantification splitting (`main.tex:683`).
- `Papers.arxiv_2408_07980.isGroundingFor_splitGroundForallBv` and
  `Papers.arxiv_2408_07980.isGroundingFor_splitGroundExistsBv`:
  end-to-end Model Expansion grounding soundness for arbitrary split formulas (`main.tex:683`).
-/

public section

namespace Papers.arxiv_2408_07980

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v w u' u''

/-! ### Ground instantiation into $L_1[[D]]$ (`main.tex:148-153`, `main.tex:680`) -/

section GroundInstantiation

variable {L₁ : Language} {V : Type u'} [DecidableEq V]

/-- Ground instantiation of a `Fin n`-indexed `L₁`-formula at a tuple `d : Fin n → D`,
substituting each variable $x_i$ with the domain constant $c_{d_i} \in L_1[[D]]$
(`main.tex:150-153`, `main.tex:680`). -/
def groundInstTuple {D : Type w} {n : ℕ} (ψ : L₁.Formula (Fin n)) (d : Fin n → D) :
    L₁[[D]].Sentence :=
  ((L₁.lhomWithConstants D).onFormula ψ).subst fun i : Fin n ↦ (L₁.con (d i)).term

/-- Ground instantiation of a `V`-indexed `L₁`-formula covered by layout `xs` at a tuple
`d : Fin n → D`, yielding a closed sentence $\psi[\vec{x}/\vec{d}]$ in $L_1[[D]]$. -/
def groundInst {D : Type w} {n : ℕ} (ψ : L₁.Formula V) (xs : Fin n ↪ V)
    (hfree : LayoutCovers ψ xs) (d : Fin n → D) : L₁[[D]].Sentence :=
  groundInstTuple (restrictToLayout ψ xs hfree) d

/-- Realization of `groundInstTuple` in `S₁` (with domain constants interpreted as themselves)
equals realization of `ψ` at tuple `d` in `S₁`. -/
theorem realize_groundInstTuple {D : Type w} [S₁ : L₁.Structure D] {n : ℕ}
    (ψ : L₁.Formula (Fin n)) (d : Fin n → D) :
    @Sentence.Realize L₁[[D]] D (@Language.withConstantsSelfStructure L₁ D S₁)
      (groundInstTuple ψ d) ↔ ψ.Realize d := by
  let _ : L₁[[D]].Structure D := @Language.withConstantsSelfStructure L₁ D S₁
  change (((L₁.lhomWithConstants D).onFormula ψ).subst
    fun i : Fin n ↦ (L₁.con (d i)).term).Realize default default ↔ ψ.Realize d
  rw [BoundedFormula.realize_subst]
  have hfun : (fun i : Fin n ↦ ((L₁.con (d i)).term).realize (default : Empty → D)) = d := by
    funext i
    simp [Term.realize_constants, Language.constantMap]
    rfl
  rw [hfun]
  exact (L₁.lhomWithConstants D).realize_onFormula ψ

/-- Realization of `groundInst` in `S₁` equals realization of `restrictToLayout ψ xs hfree` at
`d` in `S₁`. -/
theorem realize_groundInst {D : Type w} [S₁ : L₁.Structure D] {n : ℕ}
    (ψ : L₁.Formula V) (xs : Fin n ↪ V) (hfree : LayoutCovers ψ xs) (d : Fin n → D) :
    @Sentence.Realize L₁[[D]] D (@Language.withConstantsSelfStructure L₁ D S₁)
      (groundInst ψ xs hfree d) ↔ (restrictToLayout ψ xs hfree).Realize d :=
  realize_groundInstTuple (restrictToLayout ψ xs hfree) d

/-- `LHom.onBoundedFormula` preserves `IsQF`. -/
private theorem isQF_onBoundedFormula {L L' : Language} {α : Type*} {l : ℕ}
    (g : L →ᴸ L') {φ : L.BoundedFormula α l} (hφ : φ.IsQF) :
    (g.onBoundedFormula φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
    cases h with
    | equal => exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)
    | rel => exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _)
  | imp _ _ ih₁ ih₂ =>
    exact BoundedFormula.IsQF.imp ih₁ ih₂

/-- `BoundedFormula.subst` preserves `IsQF`. -/
private theorem isQF_subst {L : Language} {α β : Type*} {l : ℕ}
    {φ : L.BoundedFormula α l} (hφ : φ.IsQF) (f : α → L.Term β) :
    (φ.subst f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
    cases h with
    | equal => exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)
    | rel => exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _)
  | imp _ _ ih₁ ih₂ =>
    exact BoundedFormula.IsQF.imp ih₁ ih₂

/-- Grounding a quantifier-free formula at `d` yields a quantifier-free sentence in $L_1[[D]]$. -/
theorem groundInst_isQF {D : Type w} {n : ℕ} {ψ : L₁.Formula V} (hψ : ψ.IsQF)
    (xs : Fin n ↪ V) (hfree : LayoutCovers ψ xs) (d : Fin n → D) :
    (groundInst ψ xs hfree d).IsQF :=
  isQF_subst (isQF_onBoundedFormula _ (isQF_restrictToLayout hψ xs hfree)) _

/-- `List.foldr (· ⊓ ·) ⊤` preserves `IsQF`. -/
private theorem isQF_foldr_inf {L : Language} {α : Type*} {l : ℕ}
    (fs : List (L.BoundedFormula α l)) (hfs : ∀ f ∈ fs, f.IsQF) :
    (fs.foldr (· ⊓ ·) ⊤).IsQF := by
  induction fs with
  | nil => exact BoundedFormula.IsQF.not BoundedFormula.IsQF.falsum
  | cons f fs ih =>
    have hf : f.IsQF := hfs f List.mem_cons_self
    have hrest : (fs.foldr (· ⊓ ·) ⊤).IsQF :=
      ih fun g hg ↦ hfs g (List.mem_cons_of_mem f hg)
    exact BoundedFormula.IsQF.inf hf hrest

/-- `List.foldr (· ⊔ ·) ⊥` preserves `IsQF`. -/
private theorem isQF_foldr_sup {L : Language} {α : Type*} {l : ℕ}
    (fs : List (L.BoundedFormula α l)) (hfs : ∀ f ∈ fs, f.IsQF) :
    (fs.foldr (· ⊔ ·) ⊥).IsQF := by
  induction fs with
  | nil => exact BoundedFormula.IsQF.falsum
  | cons f fs ih =>
    have hf : f.IsQF := hfs f List.mem_cons_self
    have hrest : (fs.foldr (· ⊔ ·) ⊥).IsQF :=
      ih fun g hg ↦ hfs g (List.mem_cons_of_mem f hg)
    exact BoundedFormula.IsQF.sup hf hrest

end GroundInstantiation

/-! ### Guarded grounding via bit vectors (`main.tex:680-681`) -/

section ActiveTuples

variable {L₀ : Language} {ι : Type u''} {V : Type u'}
variable {T : TypeSignature L₀ ι} {varType : V → ι} {D : Type w} [L₀.Structure D]

/-- Enumerate all tuples whose corresponding bit in `bv : BitVec W` is `1` (`true`)
(`main.tex:697`). -/
def activeTuples {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W) (bv : BitVec W) : List (Fin n → D) :=
  ((List.finRange W).filter fun k : Fin W ↦ bv[k.val]).map fun k ↦ (enc.symm k).1

/-- Membership in `activeTuples enc bv` equals membership in `setOfBv enc bv`. -/
theorem mem_activeTuples_iff {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W) (bv : BitVec W) (d : Fin n → D) :
    d ∈ activeTuples enc bv ↔ d ∈ setOfBv enc bv := by
  simp only [activeTuples, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  have hrep := representsSatSet_iff.mp (representsSatSet_setOfBv enc bv)
  constructor
  · rintro ⟨k, hbk, rfl⟩
    exact (hrep.2 k).mp hbk
  · intro hd
    have hd_dom : d ∈ tupleDomain T varType D xs := hrep.1 hd
    refine ⟨enc ⟨d, hd_dom⟩, ?_, by simp⟩
    exact (hrep.2 (enc ⟨d, hd_dom⟩)).mpr (by simpa using hd)

/-- Membership in `activeTuples enc bv` equals membership in `S` whenever `bv` represents `S`. -/
theorem mem_activeTuples_iff_of_represents {n W : ℕ} {xs : Fin n ↪ V}
    {enc : tupleDomain T varType D xs ≃ Fin W} {S : Set (Fin n → D)} {bv : BitVec W}
    (hbv : RepresentsSatSet enc S bv) (d : Fin n → D) :
    d ∈ activeTuples enc bv ↔ d ∈ S := by
  rw [mem_activeTuples_iff, hbv.setOfBv_eq]

end ActiveTuples

section GuardedGrounding

variable {L₀ L₁ : Language} {ι : Type u''} {V : Type u'} [DecidableEq V]
variable {T : TypeSignature L₀ ι} {varType : V → ι} {D : Type w} [S₀ : L₀.Structure D]

/-- Bit-vector-driven universal guarded grounding
$\bigwedge_{\vec{d} \in [\gamma :: \vec{x}]_{S_0}} \psi[\vec{x}/\vec{d}]$ in $L_1[[D]]$
(`main.tex:680`). -/
def groundForallBv {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W) (bv : BitVec W)
    (ψ : L₁.Formula V) (hψ : LayoutCovers ψ xs) : L₁[[D]].Sentence :=
  ((activeTuples enc bv).map (groundInst ψ xs hψ)).foldr (· ⊓ ·) ⊤

/-- Bit-vector-driven existential guarded grounding
$\bigvee_{\vec{d} \in [\gamma :: \vec{x}]_{S_0}} \psi[\vec{x}/\vec{d}]$ in $L_1[[D]]$
(`main.tex:680-681`). -/
def groundExistsBv {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W) (bv : BitVec W)
    (ψ : L₁.Formula V) (hψ : LayoutCovers ψ xs) : L₁[[D]].Sentence :=
  ((activeTuples enc bv).map (groundInst ψ xs hψ)).foldr (· ⊔ ·) ⊥

/-- Realization of `groundForallBv` in `S₁`: holds iff `ψ` holds on every active tuple in `bv`. -/
theorem realize_groundForallBv {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W) (bv : BitVec W)
    (ψ : L₁.Formula V) (hψ : LayoutCovers ψ xs) (S₁ : L₁.Structure D) :
    @Sentence.Realize L₁[[D]] D (@Language.withConstantsSelfStructure L₁ D S₁)
      (groundForallBv enc bv ψ hψ) ↔
      ∀ d ∈ activeTuples enc bv, (restrictToLayout ψ xs hψ).Realize d := by
  let _ : L₁[[D]].Structure D := @Language.withConstantsSelfStructure L₁ D S₁
  change BoundedFormula.Realize
    (((activeTuples enc bv).map (groundInst ψ xs hψ)).foldr (· ⊓ ·) ⊤) default default ↔ _
  rw [BoundedFormula.realize_foldr_inf]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall_congr' fun d ↦ imp_congr_right fun _ ↦ ?_
  exact realize_groundInst ψ xs hψ d

/-- Realization of `groundExistsBv` in `S₁`: holds iff `ψ` holds on some active tuple in `bv`. -/
theorem realize_groundExistsBv {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W) (bv : BitVec W)
    (ψ : L₁.Formula V) (hψ : LayoutCovers ψ xs) (S₁ : L₁.Structure D) :
    @Sentence.Realize L₁[[D]] D (@Language.withConstantsSelfStructure L₁ D S₁)
      (groundExistsBv enc bv ψ hψ) ↔
      ∃ d ∈ activeTuples enc bv, (restrictToLayout ψ xs hψ).Realize d := by
  let _ : L₁[[D]].Structure D := @Language.withConstantsSelfStructure L₁ D S₁
  change BoundedFormula.Realize
    (((activeTuples enc bv).map (groundInst ψ xs hψ)).foldr (· ⊔ ·) ⊥) default default ↔ _
  rw [BoundedFormula.realize_foldr_sup]
  simp only [List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
  exact realize_groundInst ψ xs hψ d

/-- Section 5 (`main.tex:680`): `groundForallBv` is an exact Model Expansion grounding of
$\forall \vec{x},\; \gamma \Rightarrow \psi$ whenever `bv` represents $[\gamma :: \vec{x}]_{S_0}$.
-/
theorem isGroundingFor_groundForallBv {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (γ : L₀.Formula V) (hγ : LayoutCovers γ xs)
    (ψ : L₁.Formula V) (hψ : LayoutCovers ψ xs)
    {bv : BitVec W} (hbv : RepresentsSatSet enc (satSet T varType D γ xs hγ) bv) :
    IsGroundingFor
      (typedAlls (T.map (LHom.sumInl : L₀ →ᴸ L₀.sum L₁)) varType
        ((LHom.sumInl.onFormula γ).imp (LHom.sumInr.onFormula ψ)) xs
        (layoutCovers_imp_iff.mpr ⟨hγ.onFormula LHom.sumInl, hψ.onFormula LHom.sumInr⟩))
      D
      (groundForallBv enc bv ψ hψ) := by
  rw [isGroundingFor_iff]
  intro S₁
  rw [realize_groundForallBv]
  let _ : (L₀.sum L₁).Structure D := @Language.sumStructure L₀ L₁ D S₀ S₁
  rw [realize_typedAlls]
  have hdom : tupleDomain (T.map (LHom.sumInl : L₀ →ᴸ L₀.sum L₁)) varType D xs =
      tupleDomain T varType D xs := by
    ext d
    simp [mem_tupleDomain_iff]
  rw [hdom]
  constructor
  · intro h d hd
    rw [realize_restrictToLayout_imp,
      realize_restrictToLayout_onFormula LHom.sumInl γ xs hγ,
      realize_restrictToLayout_onFormula LHom.sumInr ψ xs hψ]
    intro hγd
    have hsat : d ∈ satSet T varType D γ xs hγ := by
      rw [mem_satSet_iff]
      exact ⟨hd, hγd⟩
    exact h d ((mem_activeTuples_iff_of_represents hbv d).mpr hsat)
  · intro h d hd_act
    have hd_sat : d ∈ satSet T varType D γ xs hγ :=
      (mem_activeTuples_iff_of_represents hbv d).mp hd_act
    rw [mem_satSet_iff] at hd_sat
    have hstep := h d hd_sat.1
    rw [realize_restrictToLayout_imp,
      realize_restrictToLayout_onFormula LHom.sumInl γ xs hγ,
      realize_restrictToLayout_onFormula LHom.sumInr ψ xs hψ] at hstep
    exact hstep hd_sat.2

/-- Section 5 (`main.tex:680-681`): `groundExistsBv` is an exact Model Expansion grounding of
$\exists \vec{x},\; \gamma \land \psi$ whenever `bv` represents $[\gamma :: \vec{x}]_{S_0}$. -/
theorem isGroundingFor_groundExistsBv {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (γ : L₀.Formula V) (hγ : LayoutCovers γ xs)
    (ψ : L₁.Formula V) (hψ : LayoutCovers ψ xs)
    {bv : BitVec W} (hbv : RepresentsSatSet enc (satSet T varType D γ xs hγ) bv) :
    IsGroundingFor
      (typedExs (T.map (LHom.sumInl : L₀ →ᴸ L₀.sum L₁)) varType
        ((LHom.sumInl.onFormula γ) ⊓ (LHom.sumInr.onFormula ψ)) xs
        (layoutCovers_inf_iff.mpr ⟨hγ.onFormula LHom.sumInl, hψ.onFormula LHom.sumInr⟩))
      D
      (groundExistsBv enc bv ψ hψ) := by
  rw [isGroundingFor_iff]
  intro S₁
  rw [realize_groundExistsBv]
  let _ : (L₀.sum L₁).Structure D := @Language.sumStructure L₀ L₁ D S₀ S₁
  rw [realize_typedExs]
  have hdom : tupleDomain (T.map (LHom.sumInl : L₀ →ᴸ L₀.sum L₁)) varType D xs =
      tupleDomain T varType D xs := by
    ext d
    simp [mem_tupleDomain_iff]
  rw [hdom]
  constructor
  · rintro ⟨d, hd_act, hψd⟩
    have hd_sat : d ∈ satSet T varType D γ xs hγ :=
      (mem_activeTuples_iff_of_represents hbv d).mp hd_act
    rw [mem_satSet_iff] at hd_sat
    refine ⟨d, hd_sat.1, ?_⟩
    rw [realize_restrictToLayout_inf,
      realize_restrictToLayout_onFormula LHom.sumInl γ xs hγ,
      realize_restrictToLayout_onFormula LHom.sumInr ψ xs hψ]
    exact ⟨hd_sat.2, hψd⟩
  · rintro ⟨d, hd, hbody⟩
    rw [realize_restrictToLayout_inf,
      realize_restrictToLayout_onFormula LHom.sumInl γ xs hγ,
      realize_restrictToLayout_onFormula LHom.sumInr ψ xs hψ] at hbody
    have hsat : d ∈ satSet T varType D γ xs hγ := by
      rw [mem_satSet_iff]
      exact ⟨hd, hbody.1⟩
    exact ⟨d, (mem_activeTuples_iff_of_represents hbv d).mpr hsat, hbody.2⟩

/-- When `ψ` is quantifier-free, `groundForallBv` is a quantifier-free sentence in $L_1[[D]]$. -/
theorem groundForallBv_isQF {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W) (bv : BitVec W)
    {ψ : L₁.Formula V} (hψ_qf : ψ.IsQF) (hψ : LayoutCovers ψ xs) :
    (groundForallBv enc bv ψ hψ).IsQF := by
  refine isQF_foldr_inf _ fun f hf ↦ ?_
  rw [List.mem_map] at hf
  obtain ⟨d, _, rfl⟩ := hf
  exact groundInst_isQF hψ_qf xs hψ d

/-- When `ψ` is quantifier-free, `groundExistsBv` is a quantifier-free sentence in $L_1[[D]]$. -/
theorem groundExistsBv_isQF {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W) (bv : BitVec W)
    {ψ : L₁.Formula V} (hψ_qf : ψ.IsQF) (hψ : LayoutCovers ψ xs) :
    (groundExistsBv enc bv ψ hψ).IsQF := by
  refine isQF_foldr_sup _ fun f hf ↦ ?_
  rw [List.mem_map] at hf
  obtain ⟨d, _, rfl⟩ := hf
  exact groundInst_isQF hψ_qf xs hψ d

end GuardedGrounding

/-! ### Quantification splitting over $m$ interpreted subformulas (`main.tex:683`) -/

section QuantificationSplitting

/-- Language of `m` nullary placeholder predicates representing maximal interpreted subformulas
$\gamma_1, \dots, \gamma_m$ in a formula context (`main.tex:683`). -/
@[expose]
def slotLang (m : ℕ) : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 0 => Fin m
    | _ + 1 => Empty

/-- The `i`-th slot atom in `(L.sum (slotLang m)).Formula V`. -/
def slotAtom {L : Language} {V : Type u'} (m : ℕ) (i : Fin m) :
    (L.sum (slotLang m)).Formula V :=
  Relations.formula (L := L.sum (slotLang m)) (n := 0) (Sum.inr i) Fin.elim0

/-- Strip the empty function symbols of `slotLang m` from a term in `L.sum (slotLang m)`. -/
def unslotTerm {L : Language} {α : Type*} {m : ℕ} :
    (L.sum (slotLang m)).Term α → L.Term α
  | .var a => .var a
  | .func (.inl f) ts => .func f fun i ↦ unslotTerm (ts i)
  | .func (.inr e) _ => Empty.elim e

/-- `unslotTerm` preserves `Term.varFinsetLeft`. -/
private theorem varFinsetLeft_unslotTerm {L : Language} {V : Type u'} [DecidableEq V] {m l : ℕ}
    (t : (L.sum (slotLang m)).Term (V ⊕ Fin l)) :
    (unslotTerm t).varFinsetLeft = t.varFinsetLeft := by
  induction t with
  | var a => cases a <;> rfl
  | func f ts ih =>
    cases f with
    | inl f =>
      simp only [unslotTerm, Term.varFinsetLeft]
      exact Finset.biUnion_congr rfl fun i _ ↦ ih i
    | inr e => exact Empty.elim e

/-- Lift a formula `φ : L.Formula V` (zero bound variables) to `L.BoundedFormula V l` without
variable capture, shifting any inner bound variables of `φ` above the `l` outer binders. -/
private def liftFormulaTo {L : Language} {V : Type u'} :
    (l : ℕ) → L.Formula V → L.BoundedFormula V l
  | 0, φ => φ
  | l + 1, φ => (φ.liftAt (l + 1) 0).castLE (Nat.zero_add (l + 1)).le

/-- Substitute `m` formulas `γ : Fin m → L.Formula V` into the `m` nullary slots of a context
`C : (L.sum (slotLang m)).BoundedFormula V l`. Because each `γ i` has no open bound variables,
capture-avoiding lifting via `liftFormulaTo` (`BoundedFormula.liftAt`) preserves semantics. -/
def substSlots {L : Language} {V : Type u'} {m : ℕ} (γ : Fin m → L.Formula V) :
    ∀ {l : ℕ}, (L.sum (slotLang m)).BoundedFormula V l → L.BoundedFormula V l
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (unslotTerm t₁) (unslotTerm t₂)
  | _, .rel (.inl R) ts => .rel R fun i ↦ unslotTerm (ts i)
  | l, @BoundedFormula.rel _ _ _ 0 (.inr r) _ => liftFormulaTo l (γ r)
  | _, @BoundedFormula.rel _ _ _ (_ + 1) (.inr r) _ => Empty.elim r
  | _, .imp φ₁ φ₂ => .imp (substSlots γ φ₁) (substSlots γ φ₂)
  | _, .all φ => .all (substSlots γ φ)

/-- Substitute truth constants `⊤`/`⊥` for the `m` nullary slots of `C` according to
`b : Fin m → Bool` (`main.tex:683`). -/
def substSlotsBool {L : Language} {V : Type u'} {m : ℕ} (b : Fin m → Bool) :
    ∀ {l : ℕ}, (L.sum (slotLang m)).BoundedFormula V l → L.BoundedFormula V l
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (unslotTerm t₁) (unslotTerm t₂)
  | _, .rel (.inl R) ts => .rel R fun i ↦ unslotTerm (ts i)
  | _, @BoundedFormula.rel _ _ _ 0 (.inr r) _ => if b r then ⊤ else ⊥
  | _, @BoundedFormula.rel _ _ _ (_ + 1) (.inr r) _ => Empty.elim r
  | _, .imp φ₁ φ₂ => .imp (substSlotsBool b φ₁) (substSlotsBool b φ₂)
  | _, .all φ => .all (substSlotsBool b φ)

/-- `substSlotsBool` evaluates `slotAtom m i` to `⊤` or `⊥`. -/
@[simp]
theorem substSlotsBool_slotAtom {L : Language} {V : Type u'} {m : ℕ}
    (b : Fin m → Bool) (i : Fin m) :
    substSlotsBool b (slotAtom (L := L) (V := V) m i) = if b i then ⊤ else ⊥ := by
  rfl

/-- `substSlotsBool` distributes over `BoundedFormula.imp`. -/
@[simp]
theorem substSlotsBool_imp {L : Language} {V : Type u'} {m l : ℕ} (b : Fin m → Bool)
    (C₁ C₂ : (L.sum (slotLang m)).BoundedFormula V l) :
    substSlotsBool b (C₁.imp C₂) = (substSlotsBool b C₁).imp (substSlotsBool b C₂) := by
  rfl

/-- `substSlotsBool` distributes over `BoundedFormula.not`. -/
@[simp]
theorem substSlotsBool_not {L : Language} {V : Type u'} {m l : ℕ} (b : Fin m → Bool)
    (C : (L.sum (slotLang m)).BoundedFormula V l) :
    substSlotsBool b C.not = (substSlotsBool b C).not := by
  rfl

/-- `substSlotsBool` distributes over conjunction `⊓`. -/
@[simp]
theorem substSlotsBool_inf {L : Language} {V : Type u'} {m l : ℕ} (b : Fin m → Bool)
    (C₁ C₂ : (L.sum (slotLang m)).BoundedFormula V l) :
    substSlotsBool b (C₁ ⊓ C₂) = substSlotsBool b C₁ ⊓ substSlotsBool b C₂ := by
  rfl

/-- `substSlotsBool` distributes over disjunction `⊔`. -/
@[simp]
theorem substSlotsBool_sup {L : Language} {V : Type u'} {m l : ℕ} (b : Fin m → Bool)
    (C₁ C₂ : (L.sum (slotLang m)).BoundedFormula V l) :
    substSlotsBool b (C₁ ⊔ C₂) = substSlotsBool b C₁ ⊔ substSlotsBool b C₂ := by
  rfl

/-- `unslotTerm` is a left inverse to `LHom.sumInl.onTerm`. -/
private theorem unslotTerm_onTerm_sumInl {L : Language} {α : Type*} {m : ℕ} (t : L.Term α) :
    unslotTerm ((LHom.sumInl : L →ᴸ L.sum (slotLang m)).onTerm t) = t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [LHom.onTerm, LHom.sumInl_onFunction, unslotTerm]
    congr 1
    funext i
    exact ih i

/-- `substSlotsBool` acts as the identity on formulas coming purely from `L` via `LHom.sumInl`. -/
@[simp]
theorem substSlotsBool_onBoundedFormula_sumInl {L : Language} {V : Type u'} {m l : ℕ}
    (b : Fin m → Bool) (ψ : L.BoundedFormula V l) :
    substSlotsBool b ((LHom.sumInl : L →ᴸ L.sum (slotLang m)).onBoundedFormula ψ) = ψ := by
  induction ψ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [LHom.onBoundedFormula, Term.bdEqual, substSlotsBool, unslotTerm_onTerm_sumInl]
  | rel R ts =>
    simp only [LHom.onBoundedFormula, LHom.sumInl_onRelation, Relations.boundedFormula,
      substSlotsBool, Function.comp_apply, unslotTerm_onTerm_sumInl]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [LHom.onBoundedFormula, substSlotsBool, ih₁, ih₂]
  | all ψ ih =>
    simp only [LHom.onBoundedFormula, substSlotsBool, ih]

/-- `substSlotsBool` preserves `IsQF`. -/
theorem isQF_substSlotsBool {L : Language} {V : Type u'} {m l : ℕ} (b : Fin m → Bool)
    {C : (L.sum (slotLang m)).BoundedFormula V l} (hC : C.IsQF) :
    (substSlotsBool b C).IsQF := by
  induction hC with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
    cases h with
    | equal => exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)
    | @rel k R ts =>
      cases R with
      | inl R => exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _)
      | inr r =>
        cases k with
        | zero =>
          change (if b r then (⊤ : L.BoundedFormula V _) else ⊥).IsQF
          split
          · exact BoundedFormula.IsQF.not BoundedFormula.IsQF.falsum
          · exact BoundedFormula.IsQF.falsum
        | succ _ => exact Empty.elim r
  | imp _ _ ih₁ ih₂ => exact BoundedFormula.IsQF.imp ih₁ ih₂

/-- Free variables of `substSlotsBool b C` are contained in `C.freeVarFinset`. -/
theorem freeVarFinset_substSlotsBool_subset {L : Language} {V : Type u'} [DecidableEq V] {m l : ℕ}
    (b : Fin m → Bool) (C : (L.sum (slotLang m)).BoundedFormula V l) :
    (substSlotsBool b C).freeVarFinset ⊆ C.freeVarFinset := by
  induction C with
  | falsum => exact Finset.Subset.refl _
  | equal t₁ t₂ =>
    simp only [substSlotsBool, BoundedFormula.freeVarFinset, varFinsetLeft_unslotTerm]
    exact Finset.Subset.refl _
  | @rel _ k R ts =>
    cases R with
    | inl R =>
      simp only [substSlotsBool, BoundedFormula.freeVarFinset, varFinsetLeft_unslotTerm]
      exact Finset.Subset.refl _
    | inr r =>
      cases k with
      | zero =>
        change (if b r then (⊤ : L.BoundedFormula V _) else ⊥).freeVarFinset ⊆ _
        cases b r <;> simp
      | succ _ => exact Empty.elim r
  | imp C₁ C₂ ih₁ ih₂ =>
    simp only [substSlotsBool, BoundedFormula.freeVarFinset]
    exact Finset.union_subset_union ih₁ ih₂
  | all C ih => exact ih

/-- `LayoutCovers` for `substSlotsBool b C` follows from `LayoutCovers C xs`. -/
theorem LayoutCovers.substSlotsBool {L : Language} {V : Type u'} [DecidableEq V] {m n : ℕ}
    {C : (L.sum (slotLang m)).Formula V} {xs : Fin n ↪ V}
    (hC : LayoutCovers C xs) (b : Fin m → Bool) :
    LayoutCovers (Papers.arxiv_2408_07980.substSlotsBool b C) xs :=
  fun v hv ↦ hC v (freeVarFinset_substSlotsBool_subset b C hv)

/-- `liftFormulaTo` preserves `freeVarFinset`. -/
private theorem freeVarFinset_liftFormulaTo {L : Language} {V : Type u'} [DecidableEq V]
    (l : ℕ) (φ : L.Formula V) :
    (liftFormulaTo l φ).freeVarFinset = φ.freeVarFinset := by
  have hcast : ∀ {a b : ℕ} (h : a ≤ b) (ψ : L.BoundedFormula V a),
      (ψ.castLE h).freeVarFinset = ψ.freeVarFinset := by
    have ht : ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (t : L.Term (V ⊕ Fin k₁)),
        (t.relabel (Sum.map id (Fin.castLE hk))).varFinsetLeft = t.varFinsetLeft := by
      intro k₁ k₂ hk t
      induction t with
      | var a => cases a <;> rfl
      | func f ts iht =>
        simp only [Term.relabel, Term.varFinsetLeft]
        exact Finset.biUnion_congr rfl fun i _ ↦ iht i
    intro a b h ψ
    induction ψ generalizing b with
    | falsum => rfl
    | equal _ _ => simp only [BoundedFormula.castLE, BoundedFormula.freeVarFinset, ht]
    | rel _ _ =>
      simp only [BoundedFormula.castLE, BoundedFormula.freeVarFinset, Function.comp_apply, ht]
    | imp _ _ ih₁ ih₂ => simp [BoundedFormula.castLE, ih₁ h, ih₂ h]
    | all _ ih => exact ih (Nat.succ_le_succ h)
  have hlift : ∀ {a : ℕ} (n' m : ℕ) (ψ : L.BoundedFormula V a),
      (ψ.liftAt n' m).freeVarFinset = ψ.freeVarFinset := by
    have ht : ∀ {a : ℕ} (n' m : ℕ) (t : L.Term (V ⊕ Fin a)),
        (t.liftAt n' m).varFinsetLeft = t.varFinsetLeft := by
      intro a n' m t
      induction t with
      | var x => cases x <;> rfl
      | func f ts iht =>
        simp only [Term.liftAt, Term.relabel, Term.varFinsetLeft]
        exact Finset.biUnion_congr rfl fun i _ ↦ iht i
    intro a n' m ψ
    induction ψ with
    | falsum => rfl
    | equal _ _ =>
      simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset, ht]
    | rel _ _ =>
      simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset, ht]
    | imp φ₁ φ₂ ih₁ ih₂ =>
      change (φ₁.liftAt n' m).freeVarFinset ∪ (φ₂.liftAt n' m).freeVarFinset =
        φ₁.freeVarFinset ∪ φ₂.freeVarFinset
      rw [ih₁, ih₂]
    | all _ ih =>
      simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
        hcast] at ih ⊢
      exact ih
  cases l with
  | zero => rfl
  | succ l =>
    simp only [liftFormulaTo, hcast, hlift]

/-- Free variables of `substSlots γ C` lie in `C.freeVarFinset ∪ ⋃ i, (γ i).freeVarFinset`. -/
theorem freeVarFinset_substSlots_subset {L : Language} {V : Type u'} [DecidableEq V] {m l : ℕ}
    (γ : Fin m → L.Formula V) (C : (L.sum (slotLang m)).BoundedFormula V l) :
    ∀ v ∈ (substSlots γ C).freeVarFinset,
      v ∈ C.freeVarFinset ∨ ∃ i : Fin m, v ∈ (γ i).freeVarFinset := by
  induction C with
  | falsum => intro v hv; simp [substSlots] at hv
  | equal t₁ t₂ =>
    intro v hv
    simp only [substSlots, BoundedFormula.freeVarFinset, varFinsetLeft_unslotTerm] at hv ⊢
    exact Or.inl hv
  | @rel _ k R ts =>
    cases R with
    | inl R =>
      intro v hv
      simp only [substSlots, BoundedFormula.freeVarFinset, varFinsetLeft_unslotTerm] at hv ⊢
      exact Or.inl hv
    | inr r =>
      cases k with
      | zero =>
        intro v hv
        dsimp [substSlots] at hv
        rw [freeVarFinset_liftFormulaTo] at hv
        exact Or.inr ⟨r, hv⟩
      | succ _ => exact Empty.elim r
  | imp C₁ C₂ ih₁ ih₂ =>
    intro v hv
    simp only [substSlots, BoundedFormula.freeVarFinset, Finset.mem_union] at hv ⊢
    rcases hv with hv₁ | hv₂
    · rcases ih₁ v hv₁ with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases ih₂ v hv₂ with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  | all C ih => exact ih

/-- `LayoutCovers` for `substSlots γ C` follows from `LayoutCovers C xs` and
`∀ i, LayoutCovers (γ i) xs`. -/
theorem LayoutCovers.substSlots {L : Language} {V : Type u'} [DecidableEq V] {m n : ℕ}
    {C : (L.sum (slotLang m)).Formula V} {γ : Fin m → L.Formula V} {xs : Fin n ↪ V}
    (hC : LayoutCovers C xs) (hγ : ∀ i : Fin m, LayoutCovers (γ i) xs) :
    LayoutCovers (Papers.arxiv_2408_07980.substSlots γ C) xs := by
  intro v hv
  rcases freeVarFinset_substSlots_subset γ C v hv with h | ⟨i, hi⟩
  · exact hC v h
  · exact hγ i v hi

/-- Realizing `liftFormulaTo l φ` at `(v, ys)` equals `φ.Realize v`. -/
private theorem realize_liftFormulaTo {L : Language} {V : Type u'} {D : Type w} [L.Structure D]
    (l : ℕ) (φ : L.Formula V) (v : V → D) (ys : Fin l → D) :
    (liftFormulaTo l φ).Realize v ys ↔ φ.Realize v := by
  cases l with
  | zero =>
    have hys : ys = default := funext finZeroElim
    rw [hys]
    rfl
  | succ l =>
    simp only [liftFormulaTo]
    rw [BoundedFormula.realize_castLE_of_eq (Nat.zero_add (l + 1)),
      BoundedFormula.realize_liftAt (Nat.le_refl 0), Formula.Realize]
    have h0 : (ys ∘ Fin.cast (Nat.zero_add (l + 1))) ∘
        (fun i : Fin 0 ↦ if (i : ℕ) < 0 then Fin.castAdd (l + 1) i else Fin.addNat i (l + 1)) =
        default := funext finZeroElim
    rw [h0]

/-- Key substitution theorem for quantification splitting: at any valuation `v`, if
`b : Fin m → Bool` matches the truth values of `γ 0, ..., γ (m - 1)` at `v`, then `substSlots γ C`
and `substSlotsBool b C` have the exact same truth value. -/
theorem realize_substSlots_iff_substSlotsBool {L : Language} {V : Type u'} {D : Type w}
    [L.Structure D] {m l : ℕ} (C : (L.sum (slotLang m)).BoundedFormula V l)
    (γ : Fin m → L.Formula V) (b : Fin m → Bool)
    (v : V → D) (ys : Fin l → D)
    (hb : ∀ i : Fin m, b i = true ↔ (γ i).Realize v) :
    (substSlots γ C).Realize v ys ↔ (substSlotsBool b C).Realize v ys := by
  induction C with
  | falsum => rfl
  | equal t₁ t₂ => rfl
  | @rel _ k R ts =>
    cases R with
    | inl R => rfl
    | inr r =>
      cases k with
      | zero =>
        dsimp [substSlots, substSlotsBool]
        rw [realize_liftFormulaTo]
        cases hbr : b r with
        | true =>
          simp only [↓reduceIte, BoundedFormula.realize_top, iff_true]
          exact (hb r).mp hbr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_bot, iff_false]
          intro hγr
          have ht := (hb r).mpr hγr
          rw [hbr] at ht
          exact Bool.false_ne_true ht
      | succ _ => exact Empty.elim r
  | imp C₁ C₂ ih₁ ih₂ =>
    simp only [substSlots, substSlotsBool, BoundedFormula.Realize, ih₁ ys, ih₂ ys]
  | all C ih =>
    simp only [substSlots, substSlotsBool, BoundedFormula.Realize]
    exact forall_congr' fun a ↦ ih (Fin.snoc ys a)

/-- Specialization of `realize_substSlots_iff_substSlotsBool` to formulas (`l = 0`). -/
theorem realize_substSlots_iff_substSlotsBool_formula {L : Language} {V : Type u'} {D : Type w}
    [L.Structure D] {m : ℕ} (C : (L.sum (slotLang m)).Formula V)
    (γ : Fin m → L.Formula V) (b : Fin m → Bool) (v : V → D)
    (hb : ∀ i : Fin m, b i = true ↔ (γ i).Realize v) :
    Formula.Realize (substSlots γ C) v ↔ Formula.Realize (substSlotsBool b C) v :=
  realize_substSlots_iff_substSlotsBool C γ b v default hb

/-- The signed conjunction $\bigwedge_{i=1}^m (\neg)\gamma_i$ corresponding to a truth assignment
`b : Fin m → Bool` (`main.tex:683`). -/
def signConj {L : Language} {V : Type u'} {m : ℕ} (γ : Fin m → L.Formula V)
    (b : Fin m → Bool) : L.Formula V :=
  (List.finRange m).foldr (fun i acc ↦ (if b i then γ i else (γ i).not) ⊓ acc) ⊤

/-- Semantics of `signConj`: holds at `v` iff `b` records the exact truth values of `γ` at `v`. -/
theorem realize_signConj_iff {L : Language} {V : Type u'} {D : Type w} [L.Structure D] {m : ℕ}
    (γ : Fin m → L.Formula V) (b : Fin m → Bool) (v : V → D) :
    (signConj γ b).Realize v ↔ ∀ i : Fin m, b i = true ↔ (γ i).Realize v := by
  have hfold : ∀ (l : List (Fin m)),
      (l.foldr (fun i acc ↦ (if b i then γ i else (γ i).not) ⊓ acc) ⊤).Realize v ↔
        ∀ i ∈ l, b i = true ↔ (γ i).Realize v := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.foldr_cons, Formula.realize_inf, ih, List.mem_cons, forall_eq_or_imp]
      refine and_congr_left fun _ ↦ ?_
      cases b i <;> simp
  simpa [signConj] using hfold (List.finRange m)

/-- `LayoutCovers` for `signConj γ b` follows from `∀ i, LayoutCovers (γ i) xs`. -/
theorem layoutCovers_signConj {L : Language} {V : Type u'} [DecidableEq V] {m n : ℕ}
    {γ : Fin m → L.Formula V} {xs : Fin n ↪ V}
    (hγ : ∀ i : Fin m, LayoutCovers (γ i) xs) (b : Fin m → Bool) :
    LayoutCovers (signConj γ b) xs := by
  have hfold : ∀ (l : List (Fin m)),
      LayoutCovers (l.foldr (fun i acc ↦ (if b i then γ i else (γ i).not) ⊓ acc) ⊤) xs := by
    intro l
    induction l with
    | nil =>
      intro v hv
      simp [Top.top, BoundedFormula.not] at hv
    | cons i l ih =>
      rw [List.foldr_cons, layoutCovers_inf_iff]
      refine ⟨?_, ih⟩
      cases b i
      · simp [layoutCovers_not_iff, hγ i]
      · simp [hγ i]
  exact hfold (List.finRange m)

/-- Realizing `restrictToLayout (signConj γ b) xs _` at `d` checks that `b` matches the truth
values of `restrictToLayout (γ i) xs _` at `d`. -/
theorem realize_restrictToLayout_signConj {L : Language} {V : Type u'} [DecidableEq V]
    {D : Type w} [L.Structure D] {m n : ℕ}
    (γ : Fin m → L.Formula V) (xs : Fin n ↪ V)
    (hγ : ∀ i : Fin m, LayoutCovers (γ i) xs) (b : Fin m → Bool) (d : Fin n → D) :
    (restrictToLayout (signConj γ b) xs (layoutCovers_signConj hγ b)).Realize d ↔
      ∀ i : Fin m, b i = true ↔ (restrictToLayout (γ i) xs (hγ i)).Realize d := by
  have hfold : ∀ (l : List (Fin m))
      (hl : LayoutCovers (l.foldr (fun i acc ↦ (if b i then γ i else (γ i).not) ⊓ acc) ⊤) xs),
      (restrictToLayout (l.foldr (fun i acc ↦ (if b i then γ i else (γ i).not) ⊓ acc) ⊤) xs
        hl).Realize d ↔
        ∀ i ∈ l, b i = true ↔ (restrictToLayout (γ i) xs (hγ i)).Realize d := by
    intro l
    induction l with
    | nil =>
      intro hl
      simp
    | cons i l ih =>
      intro hl
      have hl' : LayoutCovers ((if b i then γ i else (γ i).not) ⊓
          l.foldr (fun j acc ↦ (if b j then γ j else (γ j).not) ⊓ acc) ⊤) xs := hl
      change (restrictToLayout ((if b i then γ i else (γ i).not) ⊓
        l.foldr (fun j acc ↦ (if b j then γ j else (γ j).not) ⊓ acc) ⊤) xs hl').Realize d ↔ _
      rw [realize_restrictToLayout_inf, ih]
      simp only [List.mem_cons, forall_eq_or_imp]
      refine and_congr_left fun _ ↦ ?_
      have hbranch : ∀ (c : Bool) (hc : LayoutCovers (if c then γ i else (γ i).not) xs),
          (restrictToLayout (if c then γ i else (γ i).not) xs hc).Realize d ↔
            (c = true ↔ (restrictToLayout (γ i) xs (hγ i)).Realize d) := by
        intro c
        cases c with
        | false =>
          intro hc
          simp only [Bool.false_eq_true, ↓reduceIte, false_iff] at hc ⊢
          exact realize_restrictToLayout_not (γ i) xs hc d
        | true =>
          intro hc
          simp only [↓reduceIte, true_iff] at hc ⊢
      exact hbranch (b i) _
  simpa [signConj] using hfold (List.finRange m) (layoutCovers_signConj hγ b)

/-- The $2^m$ satisfying sets $[\bigwedge_{i=1}^m (\neg)\gamma_i :: \vec{x}]_{S_0}$ partition
$\prod_k \tau_{x_k}^{S_0}$: every typed tuple belongs to a unique branch `b : Fin m → Bool`. -/
theorem satSet_signConj_partition {L₀ : Language} {ι : Type u''} {V : Type u'} [DecidableEq V]
    {T : TypeSignature L₀ ι} {varType : V → ι} {D : Type w} [L₀.Structure D]
    {m n : ℕ} (γ : Fin m → L₀.Formula V) (xs : Fin n ↪ V)
    (hγ : ∀ i : Fin m, LayoutCovers (γ i) xs)
    {d : Fin n → D} (hd : d ∈ tupleDomain T varType D xs) :
    ∃! b : Fin m → Bool, d ∈ satSet T varType D (signConj γ b) xs (layoutCovers_signConj hγ b) := by
  classical
  refine ⟨fun i ↦ decide ((restrictToLayout (γ i) xs (hγ i)).Realize d), ?_, ?_⟩
  · dsimp only
    rw [mem_satSet_iff, realize_restrictToLayout_signConj γ xs hγ]
    exact ⟨hd, fun i ↦ decide_eq_true_iff⟩
  · intro b hb
    rw [mem_satSet_iff, realize_restrictToLayout_signConj γ xs hγ] at hb
    funext i
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hb.2 i

/-- Bit vector construction for the signed conjunction $\bigwedge_{i=1}^m (\neg)\gamma_i$ using
bitwise `&&&` and `~~~` from the $m$ bit vectors for $\gamma_0, \dots, \gamma_{m-1}$
(`main.tex:683`). -/
def bvSignConj {m W : ℕ} (bvγ : Fin m → BitVec W) (b : Fin m → Bool) : BitVec W :=
  (List.finRange m).foldr (fun i acc ↦ (if b i then bvγ i else ~~~bvγ i) &&& acc)
    (BitVec.allOnes W)

/-- `bvSignConj` represents `satSet T varType D (signConj γ b) xs _` whenever each `bvγ i`
represents `satSet T varType D (γ i) xs (hγ i)`. -/
theorem representsSatSet_bvSignConj {L₀ : Language} {ι : Type u''} {V : Type u'} [DecidableEq V]
    {T : TypeSignature L₀ ι} {varType : V → ι} {D : Type w} [L₀.Structure D]
    {m n W : ℕ} {xs : Fin n ↪ V} (enc : tupleDomain T varType D xs ≃ Fin W)
    (γ : Fin m → L₀.Formula V) (hγ : ∀ i : Fin m, LayoutCovers (γ i) xs)
    (bvγ : Fin m → BitVec W)
    (hbvγ : ∀ i : Fin m, RepresentsSatSet enc (satSet T varType D (γ i) xs (hγ i)) (bvγ i))
    (b : Fin m → Bool) :
    RepresentsSatSet enc (satSet T varType D (signConj γ b) xs (layoutCovers_signConj hγ b))
      (bvSignConj bvγ b) := by
  have hfold : ∀ (l : List (Fin m))
      (hl : LayoutCovers (l.foldr (fun i acc ↦ (if b i then γ i else (γ i).not) ⊓ acc) ⊤) xs),
      RepresentsSatSet enc
        (satSet T varType D (l.foldr (fun i acc ↦ (if b i then γ i else (γ i).not) ⊓ acc) ⊤) xs hl)
        (l.foldr (fun i acc ↦ (if b i then bvγ i else ~~~bvγ i) &&& acc) (BitVec.allOnes W)) := by
    intro l
    induction l with
    | nil =>
      intro hl
      have hl' : LayoutCovers (⊤ : L₀.Formula V) xs := hl
      change RepresentsSatSet enc (satSet T varType D ⊤ xs hl') (BitVec.allOnes W)
      rw [satSet_top]
      exact representsSatSet_allOnes enc
    | cons i l ih =>
      intro hl
      have hl' : LayoutCovers ((if b i then γ i else (γ i).not) ⊓
          l.foldr (fun j acc ↦ (if b j then γ j else (γ j).not) ⊓ acc) ⊤) xs := hl
      change RepresentsSatSet enc
        (satSet T varType D ((if b i then γ i else (γ i).not) ⊓
          l.foldr (fun j acc ↦ (if b j then γ j else (γ j).not) ⊓ acc) ⊤) xs hl')
        ((if b i then bvγ i else ~~~bvγ i) &&&
          l.foldr (fun j acc ↦ (if b j then bvγ j else ~~~bvγ j) &&& acc) (BitVec.allOnes W))
      rw [satSet_inf T varType D _ _ xs hl']
      refine RepresentsSatSet.and ?_ (ih _)
      have hbranch : ∀ (c : Bool) (hc : LayoutCovers (if c then γ i else (γ i).not) xs),
          RepresentsSatSet enc
            (satSet T varType D (if c then γ i else (γ i).not) xs hc)
            (if c then bvγ i else ~~~bvγ i) := by
        intro c
        cases c with
        | false =>
          intro hc
          have hc' : LayoutCovers (γ i).not xs := hc
          change RepresentsSatSet enc (satSet T varType D (γ i).not xs hc') (~~~bvγ i)
          rw [satSet_not T varType D (γ i) xs hc']
          exact (hbvγ i).not
        | true =>
          intro hc
          exact hbvγ i
      exact hbranch (b i) _
  exact hfold (List.finRange m) (layoutCovers_signConj hγ b)

/-- Lift an uninterpreted context `C : (L₁.sum (slotLang m)).Formula V` into
`((L₀.sum L₁).sum (slotLang m)).Formula V`. -/
def liftContext {L₀ L₁ : Language} {V : Type u'} {m : ℕ}
    (C : (L₁.sum (slotLang m)).Formula V) :
    ((L₀.sum L₁).sum (slotLang m)).Formula V :=
  (LHom.sumInr.sumMap (LHom.id (slotLang m))).onFormula C

/-- `unslotTerm` commutes with lifting via `LHom.sumInr.sumMap (LHom.id _)`. -/
private theorem unslotTerm_liftContext {L₀ L₁ : Language} {α : Type*} {m : ℕ}
    (t : (L₁.sum (slotLang m)).Term α) :
    unslotTerm ((LHom.sumInr.sumMap (LHom.id (slotLang m))).onTerm t) =
      (LHom.sumInr : L₁ →ᴸ L₀.sum L₁).onTerm (unslotTerm t) := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    cases f with
    | inl f =>
      change unslotTerm (Term.func (Sum.inl (Sum.inr f)) fun i ↦
          (LHom.sumInr.sumMap (LHom.id (slotLang m))).onTerm (ts i)) =
        Term.func (Sum.inr f) fun i ↦ (LHom.sumInr : L₁ →ᴸ L₀.sum L₁).onTerm (unslotTerm (ts i))
      simp only [unslotTerm]
      congr 1
      funext i
      exact ih i
    | inr e => exact Empty.elim e

/-- `substSlotsBool` commutes with `LHom.sumInr.onFormula` after `liftContext`. -/
private theorem substSlotsBool_liftContext {L₀ L₁ : Language} {V : Type u'} {m l : ℕ}
    (b : Fin m → Bool) (C : (L₁.sum (slotLang m)).BoundedFormula V l) :
    substSlotsBool b ((LHom.sumInr.sumMap (LHom.id (slotLang m))).onBoundedFormula C) =
      (LHom.sumInr : L₁ →ᴸ L₀.sum L₁).onBoundedFormula (substSlotsBool b C) := by
  induction C with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp [LHom.onBoundedFormula, Term.bdEqual, substSlotsBool, unslotTerm_liftContext]
  | @rel _ k R ts =>
    cases R with
    | inl R =>
      change substSlotsBool b (BoundedFormula.rel (Sum.inl (Sum.inr R))
          ((LHom.sumInr.sumMap (LHom.id (slotLang m))).onTerm ∘ ts)) =
        BoundedFormula.rel (Sum.inr R)
          ((LHom.sumInr : L₁ →ᴸ L₀.sum L₁).onTerm ∘ fun i ↦ unslotTerm (ts i))
      simp only [substSlotsBool]
      congr 1
      funext i
      exact unslotTerm_liftContext (ts i)
    | inr r =>
      cases k with
      | zero =>
        change substSlotsBool b (@BoundedFormula.rel _ _ _ 0 (Sum.inr r)
            ((LHom.sumInr.sumMap (LHom.id (slotLang m))).onTerm ∘ ts)) =
          (LHom.sumInr : L₁ →ᴸ L₀.sum L₁).onBoundedFormula (if b r then ⊤ else ⊥)
        simp only [substSlotsBool]
        cases b r <;> rfl
      | succ _ => exact Empty.elim r
  | imp C₁ C₂ ih₁ ih₂ =>
    simp only [LHom.onBoundedFormula, substSlotsBool, ih₁, ih₂]
  | all C ih =>
    simp only [LHom.onBoundedFormula, substSlotsBool, ih]

/-- `LayoutCovers` for `liftContext C` equals `LayoutCovers C`. -/
theorem LayoutCovers.liftContext {L₀ L₁ : Language} {V : Type u'} [DecidableEq V] {m n : ℕ}
    {C : (L₁.sum (slotLang m)).Formula V} {xs : Fin n ↪ V} (hC : LayoutCovers C xs) :
    LayoutCovers (Papers.arxiv_2408_07980.liftContext (L₀ := L₀) C) xs :=
  hC.onFormula _

/-- Recover an `L.Term V` from an `L.Term (V ⊕ Fin 0)`. -/
private def termOfZero {L : Language} {V : Type u'} (t : L.Term (V ⊕ Fin 0)) : L.Term V :=
  t.relabel (Sum.elim id Fin.elim0)

/-- Relabeling `termOfZero t` by `Sum.inl` recovers `t`. -/
private theorem relabel_inl_termOfZero {L : Language} {V : Type u'} (t : L.Term (V ⊕ Fin 0)) :
    (termOfZero t).relabel (Sum.inl : V → V ⊕ Fin 0) = t := by
  induction t with
  | var a => cases a with
    | inl v => rfl
    | inr i => exact Fin.elim0 i
  | func f ts ih =>
    simp only [termOfZero, Term.relabel]
    congr 1
    ext i
    exact ih i

/-- Congruence for `restrictToLayout` along a formula equality. -/
private theorem restrictToLayout_congr {L : Language} {V : Type u'} [DecidableEq V] {n : ℕ}
    {φ ψ : L.Formula V} (h : φ = ψ) (xs : Fin n ↪ V) (hφ : LayoutCovers φ xs)
    (hψ : LayoutCovers ψ xs) :
    restrictToLayout φ xs hφ = restrictToLayout ψ xs hψ := by
  subst h
  rfl

/-- Empty-domain case of `realize_restrictToLayout_substSlots` by structural recursion on `C`. -/
private theorem realize_restrictToLayout_substSlots_of_isEmpty {L₀ L₁ : Language} {V : Type u'}
    [DecidableEq V] {D : Type w} [S₀ : L₀.Structure D] (S₁ : L₁.Structure D) [hE : IsEmpty D]
    {m n : ℕ} (γ : Fin m → L₀.Formula V) (xs : Fin n ↪ V)
    (hγ : ∀ i : Fin m, LayoutCovers (γ i) xs) (b : Fin m → Bool) (d : Fin n → D)
    (hb : ∀ i : Fin m, b i = true ↔ (restrictToLayout (γ i) xs (hγ i)).Realize d) :
    ∀ (C : (L₁.sum (slotLang m)).Formula V) (hC : LayoutCovers C xs),
      @Formula.Realize (L₀.sum L₁) D (@Language.sumStructure L₀ L₁ D S₀ S₁) (Fin n)
        (restrictToLayout (substSlots (fun i ↦ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onFormula (γ i))
          (liftContext (L₀ := L₀) C)) xs
          ((hC.liftContext).substSlots (fun i ↦ (hγ i).onFormula LHom.sumInl))) d ↔
        @Formula.Realize L₁ D S₁ (Fin n)
          (restrictToLayout (substSlotsBool b C) xs (hC.substSlotsBool b)) d
  | .falsum, hC => by
    let _ : L₁.Structure D := S₁
    let _ : (L₀.sum L₁).Structure D := @Language.sumStructure L₀ L₁ D S₀ S₁
    have hsub : LayoutCovers (⊥ : (L₀.sum L₁).Formula V) xs :=
      (hC.liftContext).substSlots (fun i ↦ (hγ i).onFormula LHom.sumInl)
    have hsubR : LayoutCovers (⊥ : L₁.Formula V) xs := hC.substSlotsBool b
    change (restrictToLayout (⊥ : (L₀.sum L₁).Formula V) xs hsub).Realize d ↔
      (restrictToLayout (⊥ : L₁.Formula V) xs hsubR).Realize d
    simp only [realize_restrictToLayout_bot]
  | .equal t₁ t₂, hC => by
    let _ : L₁.Structure D := S₁
    have heq : (substSlotsBool b (BoundedFormula.equal t₁ t₂) : L₁.Formula V) =
        (termOfZero (unslotTerm t₁)).equal (termOfZero (unslotTerm t₂)) := by
      simp only [substSlotsBool, Term.equal, Term.bdEqual, relabel_inl_termOfZero]
    have hcov : LayoutCovers ((termOfZero (unslotTerm t₁)).equal (termOfZero (unslotTerm t₂))) xs :=
      heq ▸ hC.substSlotsBool b
    exact hE.elim (evalTerm (termOfZero (unslotTerm t₁)) xs (layoutCovers_equal_iff.mp hcov).1 d)
  | @BoundedFormula.rel _ _ _ k (.inl R) ts, hC => by
    let _ : L₁.Structure D := S₁
    let _ : (L₀.sum L₁).Structure D := @Language.sumStructure L₀ L₁ D S₀ S₁
    let R' : (L₀.sum L₁).Relations k := Sum.inr R
    let tsL : Fin k → (L₀.sum L₁).Term V :=
      fun i ↦ termOfZero (unslotTerm ((LHom.sumInr.sumMap (LHom.id (slotLang m))).onTerm (ts i)))
    let tsR : Fin k → L₁.Term V := fun i ↦ termOfZero (unslotTerm (ts i))
    have hL : substSlots (fun i ↦ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onFormula (γ i))
        (liftContext (L₀ := L₀) (BoundedFormula.rel (.inl R) ts)) = R'.formula tsL := by
      change substSlots (fun i ↦ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onFormula (γ i))
          (BoundedFormula.rel (Sum.inl R')
            ((LHom.sumInr.sumMap (LHom.id (slotLang m))).onTerm ∘ ts)) =
        BoundedFormula.rel R' (fun i ↦ (tsL i).relabel Sum.inl)
      simp only [substSlots, tsL, relabel_inl_termOfZero, Function.comp_apply]
    have hR : substSlotsBool b (BoundedFormula.rel (.inl R) ts) = R.formula tsR := by
      simp only [Relations.formula, Relations.boundedFormula, substSlotsBool, tsR,
        relabel_inl_termOfZero]
    have hsub := (hC.liftContext).substSlots (fun i ↦ (hγ i).onFormula LHom.sumInl)
    have hsub' : LayoutCovers (R'.formula tsL) xs := hL ▸ hsub
    have hRcov : LayoutCovers (R.formula tsR) xs := hR ▸ hC.substSlotsBool b
    change (restrictToLayout _ xs hsub).Realize d ↔
      (restrictToLayout _ xs (hC.substSlotsBool b)).Realize d
    rw [restrictToLayout_congr hL xs hsub hsub',
      restrictToLayout_congr hR xs (hC.substSlotsBool b) hRcov,
      realize_restrictToLayout_rel R' tsL, realize_restrictToLayout_rel R tsR]
    suffices ∀ a b' : Fin k → D, @RelMap (L₀.sum L₁) D _ k R' a ↔ RelMap R b' from this _ _
    intro a b'
    have hab : a = b' := funext fun i ↦ hE.elim (a i)
    rw [hab, Language.relMap_sumInr]
  | @BoundedFormula.rel _ _ _ 0 (.inr r) ts, hC => by
    let _ : L₁.Structure D := S₁
    let _ : (L₀.sum L₁).Structure D := @Language.sumStructure L₀ L₁ D S₀ S₁
    have hL : substSlots (fun i ↦ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onFormula (γ i))
        (liftContext (L₀ := L₀) (@BoundedFormula.rel _ _ _ 0 (.inr r) ts)) =
        (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onFormula (γ r) := by
      change substSlots (fun i ↦ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onFormula (γ i))
          (@BoundedFormula.rel _ _ _ 0 (Sum.inr r)
            ((LHom.sumInr.sumMap (LHom.id (slotLang m))).onTerm ∘ ts)) = _
      rfl
    have hsub := (hC.liftContext).substSlots (fun i ↦ (hγ i).onFormula LHom.sumInl)
    change (restrictToLayout _ xs hsub).Realize d ↔
      (restrictToLayout _ xs (hC.substSlotsBool b)).Realize d
    rw [restrictToLayout_congr hL xs hsub ((hγ r).onFormula LHom.sumInl),
      realize_restrictToLayout_onFormula LHom.sumInl (γ r) xs (hγ r)]
    have hR : substSlotsBool b (@BoundedFormula.rel _ _ _ 0 (.inr r) ts) =
        if b r then (⊤ : L₁.Formula V) else ⊥ := rfl
    cases hbr : b r with
    | true =>
      have hR' : substSlotsBool b (@BoundedFormula.rel _ _ _ 0 (.inr r) ts) = ⊤ := by
        simp [hR, hbr]
      rw [restrictToLayout_congr hR' xs (hC.substSlotsBool b) (hR' ▸ hC.substSlotsBool b),
        realize_restrictToLayout_top, iff_true]
      exact (hb r).mp hbr
    | false =>
      have hR' : substSlotsBool b (@BoundedFormula.rel _ _ _ 0 (.inr r) ts) = ⊥ := by
        simp [hR, hbr]
      rw [restrictToLayout_congr hR' xs (hC.substSlotsBool b) (hR' ▸ hC.substSlotsBool b),
        realize_restrictToLayout_bot, iff_false]
      intro h
      have ht := (hb r).mpr h
      rw [hbr] at ht
      exact Bool.false_ne_true ht
  | @BoundedFormula.rel _ _ _ (_ + 1) (.inr r) _, _ => Empty.elim r
  | .imp C₁ C₂, hC => by
    let _ : L₁.Structure D := S₁
    let _ : (L₀.sum L₁).Structure D := @Language.sumStructure L₀ L₁ D S₀ S₁
    have hC₁ : LayoutCovers C₁ xs := (layoutCovers_imp_iff.mp hC).1
    have hC₂ : LayoutCovers C₂ xs := (layoutCovers_imp_iff.mp hC).2
    have ih₁ := realize_restrictToLayout_substSlots_of_isEmpty S₁ γ xs hγ b d hb C₁ hC₁
    have ih₂ := realize_restrictToLayout_substSlots_of_isEmpty S₁ γ xs hγ b d hb C₂ hC₂
    have hsub : LayoutCovers (BoundedFormula.imp
        (substSlots (fun i ↦ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onFormula (γ i))
          (liftContext (L₀ := L₀) C₁))
        (substSlots (fun i ↦ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onFormula (γ i))
          (liftContext (L₀ := L₀) C₂))) xs :=
      (hC.liftContext).substSlots (fun i ↦ (hγ i).onFormula LHom.sumInl)
    have hsubR : LayoutCovers (BoundedFormula.imp (substSlotsBool b C₁)
        (substSlotsBool b C₂)) xs := hC.substSlotsBool b
    change (restrictToLayout (BoundedFormula.imp _ _) xs hsub).Realize d ↔
      (restrictToLayout (BoundedFormula.imp _ _) xs hsubR).Realize d
    rw [realize_restrictToLayout_imp, realize_restrictToLayout_imp]
    exact imp_congr ih₁ ih₂
  | .all C', hC => by
    let _ : L₁.Structure D := S₁
    let _ : (L₀.sum L₁).Structure D := @Language.sumStructure L₀ L₁ D S₀ S₁
    have hsub : LayoutCovers (∀' substSlots
        (fun i ↦ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onFormula (γ i))
        ((LHom.sumInr.sumMap (LHom.id (slotLang m))).onBoundedFormula C')) xs :=
      (hC.liftContext).substSlots (fun i ↦ (hγ i).onFormula LHom.sumInl)
    have hsubR : LayoutCovers (∀' substSlotsBool b C') xs := hC.substSlotsBool b
    change (restrictToLayout (∀' _) xs hsub).Realize d ↔
      (restrictToLayout (∀' _) xs hsubR).Realize d
    rw [realize_restrictToLayout_all_of_isEmpty, realize_restrictToLayout_all_of_isEmpty]

/-- Realization of `restrictToLayout (substSlots γ (liftContext C)) xs _` agrees with
`restrictToLayout (substSlotsBool b C) xs _` at any tuple `d` where `b` matches `γ`. -/
private theorem realize_restrictToLayout_substSlots {L₀ L₁ : Language} {V : Type u'}
    [DecidableEq V] {D : Type w} [S₀ : L₀.Structure D] (S₁ : L₁.Structure D)
    {m n : ℕ} (C : (L₁.sum (slotLang m)).Formula V) (γ : Fin m → L₀.Formula V)
    (xs : Fin n ↪ V) (hC : LayoutCovers C xs) (hγ : ∀ i : Fin m, LayoutCovers (γ i) xs)
    (b : Fin m → Bool) (d : Fin n → D)
    (hb : ∀ i : Fin m, b i = true ↔ (restrictToLayout (γ i) xs (hγ i)).Realize d) :
    @Formula.Realize (L₀.sum L₁) D (@Language.sumStructure L₀ L₁ D S₀ S₁) (Fin n)
      (restrictToLayout (substSlots (fun i ↦ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onFormula (γ i))
        (liftContext (L₀ := L₀) C)) xs
        ((hC.liftContext).substSlots (fun i ↦ (hγ i).onFormula LHom.sumInl))) d ↔
      @Formula.Realize L₁ D S₁ (Fin n)
        (restrictToLayout (substSlotsBool b C) xs (hC.substSlotsBool b)) d := by
  let _ : L₁.Structure D := S₁
  let _ : (L₀.sum L₁).Structure D := @Language.sumStructure L₀ L₁ D S₀ S₁
  by_cases hD : Nonempty D
  · obtain ⟨d₀⟩ := hD
    let ρ : V → D := fun v ↦ if hv : v ∈ Set.range xs then d (layoutIndex xs v hv) else d₀
    have hρ : ∀ k : Fin n, ρ (xs k) = d k := fun k ↦ by simp [ρ]
    have hbρ : ∀ i : Fin m,
        b i = true ↔ ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onFormula (γ i)).Realize ρ := by
      intro i
      rw [LHom.realize_onFormula, ← realize_restrictToLayout_iff (γ i) xs (hγ i) hρ]
      exact hb i
    have hsub := (hC.liftContext).substSlots (fun i ↦ (hγ i).onFormula LHom.sumInl)
    change (restrictToLayout _ xs hsub).Realize d ↔
      (restrictToLayout _ xs (hC.substSlotsBool b)).Realize d
    rw [realize_restrictToLayout_iff _ xs hsub hρ,
      realize_substSlots_iff_substSlotsBool_formula _ _ b ρ hbρ]
    have hcomm : substSlotsBool b (liftContext (L₀ := L₀) C) =
        (LHom.sumInr : L₁ →ᴸ L₀.sum L₁).onFormula (substSlotsBool b C) :=
      substSlotsBool_liftContext b C
    rw [hcomm, LHom.realize_onFormula, ← realize_restrictToLayout_iff _ xs (hC.substSlotsBool b) hρ]
  · have : IsEmpty D := not_nonempty_iff.mp hD
    exact realize_restrictToLayout_substSlots_of_isEmpty S₁ γ xs hγ b d hb C hC

/-- Section 5 (`main.tex:683`): Universal quantification splitting equivalence.
A universally quantified formula $\forall \vec{x},\; C[\gamma_1, \dots, \gamma_m]$ is semantically
equivalent to the conjunction over all $2^m$ truth assignments
$b : \mathrm{Fin}\ m \to \mathrm{Bool}$ of
$\forall \vec{x},\; (\bigwedge_{i=1}^m (\neg)\gamma_i) \Rightarrow C[b_1, \dots, b_m]$. -/
theorem quantSplit_forall {L₀ L₁ : Language} {ι : Type u''} {V : Type u'} [DecidableEq V]
    (T : TypeSignature L₀ ι) (varType : V → ι) (D : Type w)
    [S₀ : L₀.Structure D] (S₁ : L₁.Structure D)
    {m n : ℕ} (C : (L₁.sum (slotLang m)).Formula V) (γ : Fin m → L₀.Formula V)
    (xs : Fin n ↪ V) (hC : LayoutCovers C xs) (hγ : ∀ i : Fin m, LayoutCovers (γ i) xs) :
    @Sentence.Realize (L₀.sum L₁) D (@Language.sumStructure L₀ L₁ D S₀ S₁)
        (typedAlls (T.map (LHom.sumInl : L₀ →ᴸ L₀.sum L₁)) varType
          (substSlots (fun i ↦ LHom.sumInl.onFormula (γ i)) (liftContext (L₀ := L₀) C)) xs
          ((hC.liftContext).substSlots (fun i ↦ (hγ i).onFormula LHom.sumInl))) ↔
      ∀ b : Fin m → Bool,
        @Sentence.Realize (L₀.sum L₁) D (@Language.sumStructure L₀ L₁ D S₀ S₁)
          (typedAlls (T.map (LHom.sumInl : L₀ →ᴸ L₀.sum L₁)) varType
            ((LHom.sumInl.onFormula (signConj γ b)).imp
              (LHom.sumInr.onFormula (substSlotsBool b C))) xs
            (layoutCovers_imp_iff.mpr
              ⟨(layoutCovers_signConj hγ b).onFormula LHom.sumInl,
                (hC.substSlotsBool b).onFormula LHom.sumInr⟩)) := by
  let _ : (L₀.sum L₁).Structure D := @Language.sumStructure L₀ L₁ D S₀ S₁
  change D ⊨ typedAlls _ _ _ _ _ ↔ ∀ b, D ⊨ typedAlls _ _ _ _ _
  rw [realize_typedAlls]
  have hdom : tupleDomain (T.map (LHom.sumInl : L₀ →ᴸ L₀.sum L₁)) varType D xs =
      tupleDomain T varType D xs := by
    ext d
    simp [mem_tupleDomain_iff]
  rw [hdom]
  simp_rw [realize_typedAlls, hdom]
  constructor
  · intro hall b d hd
    rw [realize_restrictToLayout_imp,
      realize_restrictToLayout_onFormula LHom.sumInl (signConj γ b) xs
        (layoutCovers_signConj hγ b),
      realize_restrictToLayout_onFormula LHom.sumInr (substSlotsBool b C) xs
        (hC.substSlotsBool b),
      realize_restrictToLayout_signConj γ xs hγ]
    intro hb
    exact (realize_restrictToLayout_substSlots S₁ C γ xs hC hγ b d hb).mp (hall d hd)
  · intro hsplit d hd
    obtain ⟨b, hb_mem, _⟩ := satSet_signConj_partition (T := T) (varType := varType) γ xs hγ hd
    rw [mem_satSet_iff] at hb_mem
    have hb : ∀ i : Fin m, b i = true ↔ (restrictToLayout (γ i) xs (hγ i)).Realize d :=
      (realize_restrictToLayout_signConj γ xs hγ b d).mp hb_mem.2
    have hstep := hsplit b d hd
    rw [realize_restrictToLayout_imp,
      realize_restrictToLayout_onFormula LHom.sumInl (signConj γ b) xs
        (layoutCovers_signConj hγ b),
      realize_restrictToLayout_onFormula LHom.sumInr (substSlotsBool b C) xs
        (hC.substSlotsBool b)] at hstep
    exact (realize_restrictToLayout_substSlots S₁ C γ xs hC hγ b d hb).mpr (hstep hb_mem.2)

/-- Section 5 (`main.tex:683`): Existential quantification splitting equivalence (dual).
An existentially quantified formula $\exists \vec{x},\; C[\gamma_1, \dots, \gamma_m]$ is
semantically equivalent to the disjunction over all $2^m$ truth assignments
$b : \mathrm{Fin}\ m \to \mathrm{Bool}$ of
$\exists \vec{x},\; (\bigwedge_{i=1}^m (\neg)\gamma_i) \land C[b_1, \dots, b_m]$. -/
theorem quantSplit_exists {L₀ L₁ : Language} {ι : Type u''} {V : Type u'} [DecidableEq V]
    (T : TypeSignature L₀ ι) (varType : V → ι) (D : Type w)
    [S₀ : L₀.Structure D] (S₁ : L₁.Structure D)
    {m n : ℕ} (C : (L₁.sum (slotLang m)).Formula V) (γ : Fin m → L₀.Formula V)
    (xs : Fin n ↪ V) (hC : LayoutCovers C xs) (hγ : ∀ i : Fin m, LayoutCovers (γ i) xs) :
    @Sentence.Realize (L₀.sum L₁) D (@Language.sumStructure L₀ L₁ D S₀ S₁)
        (typedExs (T.map (LHom.sumInl : L₀ →ᴸ L₀.sum L₁)) varType
          (substSlots (fun i ↦ LHom.sumInl.onFormula (γ i)) (liftContext (L₀ := L₀) C)) xs
          ((hC.liftContext).substSlots (fun i ↦ (hγ i).onFormula LHom.sumInl))) ↔
      ∃ b : Fin m → Bool,
        @Sentence.Realize (L₀.sum L₁) D (@Language.sumStructure L₀ L₁ D S₀ S₁)
          (typedExs (T.map (LHom.sumInl : L₀ →ᴸ L₀.sum L₁)) varType
            ((LHom.sumInl.onFormula (signConj γ b)) ⊓
              (LHom.sumInr.onFormula (substSlotsBool b C))) xs
            (layoutCovers_inf_iff.mpr
              ⟨(layoutCovers_signConj hγ b).onFormula LHom.sumInl,
                (hC.substSlotsBool b).onFormula LHom.sumInr⟩)) := by
  let _ : (L₀.sum L₁).Structure D := @Language.sumStructure L₀ L₁ D S₀ S₁
  change D ⊨ typedExs _ _ _ _ _ ↔ ∃ b, D ⊨ typedExs _ _ _ _ _
  rw [realize_typedExs]
  have hdom : tupleDomain (T.map (LHom.sumInl : L₀ →ᴸ L₀.sum L₁)) varType D xs =
      tupleDomain T varType D xs := by
    ext d
    simp [mem_tupleDomain_iff]
  rw [hdom]
  simp_rw [realize_typedExs, hdom]
  constructor
  · rintro ⟨d, hd, hbody⟩
    obtain ⟨b, hb_mem, _⟩ := satSet_signConj_partition (T := T) (varType := varType) γ xs hγ hd
    rw [mem_satSet_iff] at hb_mem
    have hb : ∀ i : Fin m, b i = true ↔ (restrictToLayout (γ i) xs (hγ i)).Realize d :=
      (realize_restrictToLayout_signConj γ xs hγ b d).mp hb_mem.2
    refine ⟨b, d, hd, ?_⟩
    rw [realize_restrictToLayout_inf,
      realize_restrictToLayout_onFormula LHom.sumInl (signConj γ b) xs
        (layoutCovers_signConj hγ b),
      realize_restrictToLayout_onFormula LHom.sumInr (substSlotsBool b C) xs
        (hC.substSlotsBool b)]
    exact ⟨hb_mem.2, (realize_restrictToLayout_substSlots S₁ C γ xs hC hγ b d hb).mp hbody⟩
  · rintro ⟨b, d, hd, hbody⟩
    rw [realize_restrictToLayout_inf,
      realize_restrictToLayout_onFormula LHom.sumInl (signConj γ b) xs
        (layoutCovers_signConj hγ b),
      realize_restrictToLayout_onFormula LHom.sumInr (substSlotsBool b C) xs
        (hC.substSlotsBool b),
      realize_restrictToLayout_signConj γ xs hγ] at hbody
    exact ⟨d, hd, (realize_restrictToLayout_substSlots S₁ C γ xs hC hγ b d hbody.1).mpr hbody.2⟩

/-- Explicit finite list of all $2^m$ Boolean truth assignments `Fin m → Bool`. -/
def allBoolAssignments : (m : ℕ) → List (Fin m → Bool)
  | 0 => [Fin.elim0]
  | m + 1 =>
    (allBoolAssignments m).map (Fin.cons false) ++ (allBoolAssignments m).map (Fin.cons true)

/-- `allBoolAssignments m` has length $2^m$ (`main.tex:683`). -/
theorem length_allBoolAssignments (m : ℕ) : (allBoolAssignments m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [allBoolAssignments, ih, pow_succ, mul_two]

/-- Every Boolean assignment `b : Fin m → Bool` appears in `allBoolAssignments m`. -/
theorem mem_allBoolAssignments (m : ℕ) (b : Fin m → Bool) : b ∈ allBoolAssignments m := by
  induction m with
  | zero =>
    have hb : b = Fin.elim0 := funext finZeroElim
    subst hb
    simp [allBoolAssignments]
  | succ m ih =>
    simp only [allBoolAssignments, List.mem_append, List.mem_map]
    have hcons : Fin.cons (b 0) (Fin.tail b) = b := Fin.cons_self_tail b
    cases hb0 : b 0 with
    | false =>
      left
      exact ⟨Fin.tail b, ih (Fin.tail b), by rwa [← hb0]⟩
    | true =>
      right
      exact ⟨Fin.tail b, ih (Fin.tail b), by rwa [← hb0]⟩

/-- End-to-end bit-vector split-and-ground sentence in $L_1[[D]]$ for a universally quantified
formula $\forall \vec{x},\; C[\gamma_1, \dots, \gamma_m]$ (`main.tex:680-683`). -/
def splitGroundForallBv {L₀ L₁ : Language} {ι : Type u''} {V : Type u'} [DecidableEq V]
    {T : TypeSignature L₀ ι} {varType : V → ι} {D : Type w} [L₀.Structure D]
    {m n W : ℕ} {xs : Fin n ↪ V} (enc : tupleDomain T varType D xs ≃ Fin W)
    (bvγ : Fin m → BitVec W) (C : (L₁.sum (slotLang m)).Formula V) (hC : LayoutCovers C xs) :
    L₁[[D]].Sentence :=
  ((allBoolAssignments m).map fun b ↦
    groundForallBv enc (bvSignConj bvγ b) (substSlotsBool b C) (hC.substSlotsBool b)).foldr
      (· ⊓ ·) ⊤

/-- End-to-end bit-vector split-and-ground sentence in $L_1[[D]]$ for an existentially quantified
formula $\exists \vec{x},\; C[\gamma_1, \dots, \gamma_m]$ (`main.tex:680-683`). -/
def splitGroundExistsBv {L₀ L₁ : Language} {ι : Type u''} {V : Type u'} [DecidableEq V]
    {T : TypeSignature L₀ ι} {varType : V → ι} {D : Type w} [L₀.Structure D]
    {m n W : ℕ} {xs : Fin n ↪ V} (enc : tupleDomain T varType D xs ≃ Fin W)
    (bvγ : Fin m → BitVec W) (C : (L₁.sum (slotLang m)).Formula V) (hC : LayoutCovers C xs) :
    L₁[[D]].Sentence :=
  ((allBoolAssignments m).map fun b ↦
    groundExistsBv enc (bvSignConj bvγ b) (substSlotsBool b C) (hC.substSlotsBool b)).foldr
      (· ⊔ ·) ⊥

/-- End-to-end soundness of Section 5 (`main.tex:680-683`): `splitGroundForallBv` is an exact
Model Expansion grounding in $L_1[[D]]$ for $\forall \vec{x},\; C[\gamma_1, \dots, \gamma_m]$. -/
theorem isGroundingFor_splitGroundForallBv {L₀ L₁ : Language} {ι : Type u''} {V : Type u'}
    [DecidableEq V] {T : TypeSignature L₀ ι} {varType : V → ι} {D : Type w} [S₀ : L₀.Structure D]
    {m n W : ℕ} {xs : Fin n ↪ V} (enc : tupleDomain T varType D xs ≃ Fin W)
    (C : (L₁.sum (slotLang m)).Formula V) (hC : LayoutCovers C xs)
    (γ : Fin m → L₀.Formula V) (hγ : ∀ i : Fin m, LayoutCovers (γ i) xs)
    (bvγ : Fin m → BitVec W)
    (hbvγ : ∀ i : Fin m, RepresentsSatSet enc (satSet T varType D (γ i) xs (hγ i)) (bvγ i)) :
    IsGroundingFor
      (typedAlls (T.map (LHom.sumInl : L₀ →ᴸ L₀.sum L₁)) varType
        (substSlots (fun i ↦ LHom.sumInl.onFormula (γ i)) (liftContext (L₀ := L₀) C)) xs
        ((hC.liftContext).substSlots (fun i ↦ (hγ i).onFormula LHom.sumInl)))
      D
      (splitGroundForallBv enc bvγ C hC) := by
  rw [isGroundingFor_iff]
  intro S₁
  rw [quantSplit_forall T varType D S₁ C γ xs hC hγ]
  let _ : L₁[[D]].Structure D := @Language.withConstantsSelfStructure L₁ D S₁
  change BoundedFormula.Realize (((allBoolAssignments m).map fun b ↦
    groundForallBv enc (bvSignConj bvγ b) (substSlotsBool b C) (hC.substSlotsBool b)).foldr
      (· ⊓ ·) ⊤) default default ↔ _
  rw [BoundedFormula.realize_foldr_inf]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h b
    have hb_rep := representsSatSet_bvSignConj enc γ hγ bvγ hbvγ b
    exact ((isGroundingFor_iff.mp (isGroundingFor_groundForallBv enc (signConj γ b)
      (layoutCovers_signConj hγ b) (substSlotsBool b C) (hC.substSlotsBool b) hb_rep)) S₁).mp
        (h b (mem_allBoolAssignments m b))
  · intro h b _
    have hb_rep := representsSatSet_bvSignConj enc γ hγ bvγ hbvγ b
    exact ((isGroundingFor_iff.mp (isGroundingFor_groundForallBv enc (signConj γ b)
      (layoutCovers_signConj hγ b) (substSlotsBool b C) (hC.substSlotsBool b) hb_rep)) S₁).mpr
        (h b)

/-- End-to-end soundness of Section 5 (`main.tex:680-683`, existential dual): `splitGroundExistsBv`
is an exact Model Expansion grounding in $L_1[[D]]$ for
$\exists \vec{x},\; C[\gamma_1, \dots, \gamma_m]$. -/
theorem isGroundingFor_splitGroundExistsBv {L₀ L₁ : Language} {ι : Type u''} {V : Type u'}
    [DecidableEq V] {T : TypeSignature L₀ ι} {varType : V → ι} {D : Type w} [S₀ : L₀.Structure D]
    {m n W : ℕ} {xs : Fin n ↪ V} (enc : tupleDomain T varType D xs ≃ Fin W)
    (C : (L₁.sum (slotLang m)).Formula V) (hC : LayoutCovers C xs)
    (γ : Fin m → L₀.Formula V) (hγ : ∀ i : Fin m, LayoutCovers (γ i) xs)
    (bvγ : Fin m → BitVec W)
    (hbvγ : ∀ i : Fin m, RepresentsSatSet enc (satSet T varType D (γ i) xs (hγ i)) (bvγ i)) :
    IsGroundingFor
      (typedExs (T.map (LHom.sumInl : L₀ →ᴸ L₀.sum L₁)) varType
        (substSlots (fun i ↦ LHom.sumInl.onFormula (γ i)) (liftContext (L₀ := L₀) C)) xs
        ((hC.liftContext).substSlots (fun i ↦ (hγ i).onFormula LHom.sumInl)))
      D
      (splitGroundExistsBv enc bvγ C hC) := by
  rw [isGroundingFor_iff]
  intro S₁
  rw [quantSplit_exists T varType D S₁ C γ xs hC hγ]
  let _ : L₁[[D]].Structure D := @Language.withConstantsSelfStructure L₁ D S₁
  change BoundedFormula.Realize (((allBoolAssignments m).map fun b ↦
    groundExistsBv enc (bvSignConj bvγ b) (substSlotsBool b C) (hC.substSlotsBool b)).foldr
      (· ⊔ ·) ⊥) default default ↔ _
  rw [BoundedFormula.realize_foldr_sup]
  simp only [List.mem_map, exists_exists_and_eq_and]
  constructor
  · rintro ⟨b, _, hb_ground⟩
    have hb_rep := representsSatSet_bvSignConj enc γ hγ bvγ hbvγ b
    exact ⟨b, ((isGroundingFor_iff.mp (isGroundingFor_groundExistsBv enc (signConj γ b)
      (layoutCovers_signConj hγ b) (substSlotsBool b C) (hC.substSlotsBool b) hb_rep)) S₁).mp
        hb_ground⟩
  · rintro ⟨b, hb_mod⟩
    have hb_rep := representsSatSet_bvSignConj enc γ hγ bvγ hbvγ b
    exact ⟨b, mem_allBoolAssignments m b,
      ((isGroundingFor_iff.mp (isGroundingFor_groundExistsBv enc (signConj γ b)
        (layoutCovers_signConj hγ b) (substSlotsBool b C) (hC.substSlotsBool b) hb_rep)) S₁).mpr
          hb_mod⟩

/-- When `C` is quantifier-free, `splitGroundForallBv` is a quantifier-free sentence in $L_1[[D]]$.
-/
theorem splitGroundForallBv_isQF {L₀ L₁ : Language} {ι : Type u''} {V : Type u'} [DecidableEq V]
    {T : TypeSignature L₀ ι} {varType : V → ι} {D : Type w} [L₀.Structure D]
    {m n W : ℕ} {xs : Fin n ↪ V} (enc : tupleDomain T varType D xs ≃ Fin W)
    (bvγ : Fin m → BitVec W) {C : (L₁.sum (slotLang m)).Formula V} (hC_qf : C.IsQF)
    (hC : LayoutCovers C xs) :
    (splitGroundForallBv enc bvγ C hC).IsQF := by
  refine isQF_foldr_inf _ fun f hf ↦ ?_
  rw [List.mem_map] at hf
  obtain ⟨b, _, rfl⟩ := hf
  exact groundForallBv_isQF enc _ (isQF_substSlotsBool b hC_qf) _

/-- When `C` is quantifier-free, `splitGroundExistsBv` is a quantifier-free sentence in $L_1[[D]]$.
-/
theorem splitGroundExistsBv_isQF {L₀ L₁ : Language} {ι : Type u''} {V : Type u'} [DecidableEq V]
    {T : TypeSignature L₀ ι} {varType : V → ι} {D : Type w} [L₀.Structure D]
    {m n W : ℕ} {xs : Fin n ↪ V} (enc : tupleDomain T varType D xs ≃ Fin W)
    (bvγ : Fin m → BitVec W) {C : (L₁.sum (slotLang m)).Formula V} (hC_qf : C.IsQF)
    (hC : LayoutCovers C xs) :
    (splitGroundExistsBv enc bvγ C hC).IsQF := by
  refine isQF_foldr_sup _ fun f hf ↦ ?_
  rw [List.mem_map] at hf
  obtain ⟨b, _, rfl⟩ := hf
  exact groundExistsBv_isQF enc _ (isQF_substSlotsBool b hC_qf) _

end QuantificationSplitting

end Papers.arxiv_2408_07980

end
