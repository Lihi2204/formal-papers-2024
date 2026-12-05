module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Arrieta, Martín Hötzel Escardó,
   Ayberk Tosun, "The Patch Topology in Univalent Foundations", arXiv:2402.03134,
   https://arxiv.org/abs/2402.03134, DOI: https://doi.org/10.1017/S0960129525000088. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03134.PosetalAdjoint
public import Mathlib.Order.Nucleus

import Mathlib.Logic.Small.List

/-!
# The Frame of Scott Continuous Nuclei and the Patch Frame

Formalization of Sections 6–7 (together with Definition `defn:nucleus` and the surrounding
discussion of prenuclei in Section 3) of Igor Arrieta, Martín Hötzel Escardó, and Ayberk Tosun,
*The Patch Topology in Univalent Foundations*
(`patch-locale-full.tex`, `arXiv:2402.03134`).

We build directly on Mathlib's `Nucleus L` (a bundled `InfHom L L` with `le_apply'` and
`idempotent'`) and introduce `Prenucleus L` (inflationary `InfHom L L`) and `ScottNucleus.{v, w} L`
(`Nucleus L` satisfying `IsSmallScottContinuous`). We construct the `SemilatticeInf` and
`OrderTop` of Scott continuous nuclei, show that joins of directed families of Scott continuous
nuclei are computed pointwise, define the iterated finite-composition prenucleus
`Prenucleus.compList` (`k^*_s`) over `List I`, prove inflationarity, meet-preservation, Scott
continuity, directedness, and distributivity directly without assuming a frame of all nuclei,
equip `PatchFrame.{v, w} L` (`ScottNucleus.{v, w} L`) with a `SmallJoinFrame.{v, w}` instance,
and prove local smallness via basic ordering on compact opens when `L` is spectral.

## Main declarations

* `Papers.arxiv_2402_03134.IsSmallScottContinuous`: predicate asserting preservation of `famSup`
  on small-directed `Type w` families.
* `Papers.arxiv_2402_03134.Prenucleus`: inflationary `InfHom L L` (`Prenucleus.comp`,
  `Prenucleus.compList`).
* `Papers.arxiv_2402_03134.ScottNucleus`: `Nucleus L` satisfying `IsSmallScottContinuous.{v, w}`.
* `Papers.arxiv_2402_03134.ScottNucleus.instSemilatticeInf`,
  `Papers.arxiv_2402_03134.ScottNucleus.instOrderTop`: meet-semilattice and top nucleus.
* `Papers.arxiv_2402_03134.ScottNucleus.compList`,
  `Papers.arxiv_2402_03134.ScottNucleus.compList_isSmallScottContinuous`,
  `Papers.arxiv_2402_03134.ScottNucleus.isSmallDirected_compList`,
  `Papers.arxiv_2402_03134.ScottNucleus.compList_inf_le`: finite compositions of Scott
  continuous nuclei.
* `Papers.arxiv_2402_03134.ScottNucleus.instSmallJoinFrame`,
  `Papers.arxiv_2402_03134.PatchFrame`: the patch frame, together with
  `Papers.arxiv_2402_03134.ScottNucleus.directed_famSup_apply` and
  `Papers.arxiv_2402_03134.ScottNucleus.le_iff_forall_compact`.

## Source correspondence

* `patch-locale-full.tex`:
  * `defn:nucleus`: `Nucleus L` (from `Mathlib.Order.Nucleus`) and `Prenucleus`.
  * `defn:nuclei-semilattice`: `Nucleus.instSemilatticeInf`, `Nucleus.instBoundedOrder` (Mathlib).
  * `prop:sc-nuclei-semilattice`: `ScottNucleus.instSemilatticeInf`,
    `ScottNucleus.instOrderTop`.
  * `lem:directed-computed-pointwise`: `ScottNucleus.directed_famSup_apply`.
  * `lem:star-prenucleus`: `Prenucleus.compList`, `ScottNucleus.compList`.
  * `prop:star-ub`: `Prenucleus.compList_le_of_le`, `ScottNucleus.compList_le`.
  * `prop:star-sc`: `ScottNucleus.compList_isSmallScottContinuous`.
  * `lem:star-dir`: `Prenucleus.isSmallDirected_compList`, `ScottNucleus.isSmallDirected_compList`.
  * `lem:delta-gamma`: `Prenucleus.compList_inf_le`, `ScottNucleus.compList_inf_le`.
  * `defn:sc-join`: `ScottNucleus.famSup_apply`.
  * `prop:distributivity`: `ScottNucleus.inf_famSupNucleus_eq`.
  * `defn:patch`: `PatchFrame`, `ScottNucleus.instSmallJoinFrame`.
  * `lem:nuclei-basic-order` / `prop:basic-ordering-iff`:
    `ScottNucleus.le_iff_forall_compact`, `ScottNucleus.small_le`.

## Formalization Notes

None.
-/

public section

universe u v v₁ v₂ v₃ w

namespace Papers.arxiv_2402_03134

open Order

section ScottContinuity

/-- A map `h : L → M` between `SmallJoinFrame`s over universe `Type w` is small Scott continuous
if it preserves `famSup` of all `Type w`-indexed small-directed families (`IsSmallDirected`). -/
def IsSmallScottContinuous {L : Type v₁} {M : Type v₂}
    [SmallJoinFrame.{v₁, w} L] [SmallJoinFrame.{v₂, w} M] (h : L → M) : Prop :=
  ∀ ⦃I : Type w⦄ (d : I → L), IsSmallDirected d → h (famSup d) = famSup (fun i ↦ h (d i))

/-- Definitional formula for `IsSmallScottContinuous`. -/
lemma isSmallScottContinuous_def {L : Type v₁} {M : Type v₂}
    [SmallJoinFrame.{v₁, w} L] [SmallJoinFrame.{v₂, w} M] (h : L → M) :
    IsSmallScottContinuous.{v₁, v₂, w} h =
      (∀ ⦃I : Type w⦄ (d : I → L), IsSmallDirected d →
        h (famSup d) = famSup (fun i ↦ h (d i))) := by
  rw [IsSmallScottContinuous]

/-- Characterization of small Scott continuity. -/
@[simp, grind =]
lemma isSmallScottContinuous_iff {L : Type v₁} {M : Type v₂}
    [SmallJoinFrame.{v₁, w} L] [SmallJoinFrame.{v₂, w} M] {h : L → M} :
    IsSmallScottContinuous.{v₁, v₂, w} h ↔
      ∀ ⦃I : Type w⦄ (d : I → L), IsSmallDirected d →
        h (famSup d) = famSup (fun i ↦ h (d i)) := by
  rw [isSmallScottContinuous_def]

/-- Every small-Scott-continuous map is monotone. -/
theorem IsSmallScottContinuous.monotone {L : Type v₁} {M : Type v₂}
    [SmallJoinFrame.{v₁, w} L] [SmallJoinFrame.{v₂, w} M] {h : L → M}
    (hh : IsSmallScottContinuous.{v₁, v₂, w} h) : Monotone h := by
  intro a b hab
  let f : ULift.{w} Bool → L := fun c ↦ if c.down then a else b
  have hdir : IsSmallDirected f := ⟨⟨⟨true⟩⟩, fun x y ↦ by
    refine ⟨⟨false⟩, ?_, ?_⟩
    · cases hx : x.down <;> simp [f, hx, hab]
    · cases hy : y.down <;> simp [f, hy, hab]⟩
  have hsup : famSup f = b := by
    refine le_antisymm (SmallJoinFrame.famSup_le f fun ⟨c⟩ ↦ by cases c <;> simp [f, hab])
      (SmallJoinFrame.le_famSup f ⟨false⟩)
  have hmap := hh f hdir
  rw [hsup] at hmap
  calc h a = h (f ⟨true⟩) := rfl
    _ ≤ famSup (fun i ↦ h (f i)) := SmallJoinFrame.le_famSup (fun i ↦ h (f i)) ⟨true⟩
    _ = h b := hmap.symm

/-- Constant maps are small Scott continuous. -/
theorem isSmallScottContinuous_const {L : Type v₁} {M : Type v₂}
    [SmallJoinFrame.{v₁, w} L] [SmallJoinFrame.{v₂, w} M] (c : M) :
    IsSmallScottContinuous.{v₁, v₂, w} (fun _ : L ↦ c) := fun _ _ hd ↦ by
  obtain ⟨i₀⟩ := hd.1
  have _ : Nonempty _ := ⟨i₀⟩
  exact (SmallJoinFrame.famSup_const c).symm

/-- The identity map is small Scott continuous. -/
theorem isSmallScottContinuous_id {L : Type v₁} [SmallJoinFrame.{v₁, w} L] :
    IsSmallScottContinuous.{v₁, v₁, w} (id : L → L) :=
  fun _ _ _ ↦ rfl

/-- Composition of small-Scott-continuous maps is small Scott continuous. -/
theorem IsSmallScottContinuous.comp {K : Type v₁} {L : Type v₂} {M : Type v₃}
    [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L] [SmallJoinFrame.{v₃, w} M]
    {g : L → M} {f : K → L} (hg : IsSmallScottContinuous.{v₂, v₃, w} g)
    (hf : IsSmallScottContinuous.{v₁, v₂, w} f) :
    IsSmallScottContinuous.{v₁, v₃, w} (g ∘ f) := fun _ d hd ↦ by
  have hd' : IsSmallDirected (fun i ↦ f (d i)) := hd.comp_mono hf.monotone
  change g (f (famSup d)) = famSup (fun i ↦ g (f (d i)))
  rw [hf d hd, hg (fun i ↦ f (d i)) hd']

end ScottContinuity

section PrenucleusSection

/-- A prenucleus on a meet-semilattice `L`: a binary-meet-preserving and inflationary endomap
(`InfHom L L` with `x ≤ toFun x`). -/
structure Prenucleus (L : Type v) [SemilatticeInf L] extends InfHom L L where
  /-- Inflationarity: every element lies below its image. -/
  le_apply' (x : L) : x ≤ toFun x

namespace Prenucleus

/-- Identity prenucleus on `L`. -/
protected def id (L : Type v) [SemilatticeInf L] : Prenucleus L where
  toInfHom := InfHom.id L
  le_apply' _ := le_rfl

section SemilatticeInf

variable {L : Type v} [SemilatticeInf L]

instance instFunLike : FunLike (Prenucleus L) L L where
  coe j := j.toFun
  coe_injective f g h := by
    cases f with | mk fn hf =>
    cases g with | mk gn hg =>
    congr 1
    exact DFunLike.coe_injective h

@[simp]
lemma toFun_eq_coe (j : Prenucleus L) : j.toFun = j := rfl

@[simp]
lemma coe_toInfHom (j : Prenucleus L) : ⇑j.toInfHom = j := rfl

@[simp]
lemma coe_mk (f : InfHom L L) (h) : ⇑(mk f h) = f := rfl

@[ext]
theorem ext {j k : Prenucleus L} (h : ∀ x, j x = k x) : j = k :=
  DFunLike.ext j k h

instance instPartialOrder : PartialOrder (Prenucleus L) := .lift (⇑) DFunLike.coe_injective

@[simp, norm_cast]
lemma coe_le_coe {j k : Prenucleus L} : ⇑j ≤ ⇑k ↔ j ≤ k := Iff.rfl

/-- Pointwise characterization of the order on prenuclei. -/
lemma le_iff {j k : Prenucleus L} : j ≤ k ↔ ∀ x, j x ≤ k x := Iff.rfl

/-- Every prenucleus is inflationary (`x ≤ j x`). -/
theorem le_apply (j : Prenucleus L) (x : L) : x ≤ j x :=
  j.le_apply' x

/-- Every prenucleus preserves binary meets. -/
@[simp]
theorem map_inf (j : Prenucleus L) (x y : L) : j (x ⊓ y) = j x ⊓ j y :=
  j.map_inf' x y

/-- Every prenucleus is monotone. -/
theorem monotone (j : Prenucleus L) : Monotone j :=
  OrderHomClass.mono j.toInfHom

/-- Convert a Mathlib `Nucleus L` to a `Prenucleus L`. -/
def ofNucleus (j : Nucleus L) : Prenucleus L where
  toInfHom := j.toInfHom
  le_apply' := j.le_apply'

@[simp]
lemma ofNucleus_apply (j : Nucleus L) (x : L) : ofNucleus j x = j x := by
  rw [ofNucleus]
  rfl

@[simp]
lemma id_apply (x : L) : Prenucleus.id L x = x := by
  rw [Prenucleus.id]
  rfl

/-- Composition of prenuclei is a prenucleus. -/
def comp (k j : Prenucleus L) : Prenucleus L where
  toInfHom := k.toInfHom.comp j.toInfHom
  le_apply' x := (j.le_apply x).trans (k.le_apply (j x))

@[simp]
lemma comp_apply (k j : Prenucleus L) (x : L) : k.comp j x = k (j x) := by
  rw [comp]
  rfl

@[simp]
lemma comp_id (j : Prenucleus L) : j.comp (Prenucleus.id L) = j :=
  ext fun x ↦ by simp

@[simp]
lemma id_comp (j : Prenucleus L) : (Prenucleus.id L).comp j = j :=
  ext fun x ↦ by simp

lemma comp_assoc (l k j : Prenucleus L) : (l.comp k).comp j = l.comp (k.comp j) :=
  ext fun x ↦ by simp

/-- Iterated composition `k^*(i_0 ⋯ i_{n-1}) = k_{i_{n-1}} ∘ ⋯ ∘ k_{i_0}` of a family of
prenuclei. -/
def compList {I : Type w} (k : I → Prenucleus L) : List I → Prenucleus L
  | [] => Prenucleus.id L
  | i :: s => (compList k s).comp (k i)

@[simp]
lemma compList_nil {I : Type w} (k : I → Prenucleus L) :
    compList k [] = Prenucleus.id L := by
  rw [compList]

@[simp]
lemma compList_cons {I : Type w} (k : I → Prenucleus L) (i : I) (s : List I) :
    compList k (i :: s) = (compList k s).comp (k i) := by
  rw [compList]

/-- Concatenating lists corresponds to reverse-order composition
`compList k (s ++ t) = (compList k t).comp (compList k s)`. -/
@[simp]
lemma compList_append {I : Type w} (k : I → Prenucleus L) (s t : List I) :
    compList k (s ++ t) = (compList k t).comp (compList k s) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.cons_append, compList_cons, ih, compList_cons, comp_assoc]

/-- Directedness of the family of finite compositions `compList k` at the prenucleus level. -/
lemma isSmallDirected_compList {I : Type w} (k : I → Prenucleus L) :
    IsSmallDirected (compList k) := by
  refine ⟨⟨[]⟩, fun s t ↦ ⟨s ++ t, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [compList_append, comp_apply]
    exact (compList k t).le_apply (compList k s x)
  · rw [compList_append, comp_apply]
    exact (compList k t).monotone ((compList k s).le_apply x)

/-- Upper bound property for finite compositions of prenuclei when bounded above by a nucleus. -/
theorem compList_le_of_le {I : Type w} (k : I → Prenucleus L) (j : Nucleus L)
    (hj : ∀ i : I, k i ≤ ofNucleus j) (s : List I) :
    compList k s ≤ ofNucleus j := by
  induction s with
  | nil =>
    intro x
    simp only [compList_nil, id_apply, ofNucleus_apply]
    exact j.le_apply
  | cons i s ih =>
    intro x
    calc compList k (i :: s) x = compList k s (k i x) := by rw [compList_cons, comp_apply]
      _ ≤ compList k s (j x) := (compList k s).monotone (hj i x)
      _ ≤ j (j x) := ih (j x)
      _ = j x := j.idempotent x

/-- Lower-bound inequality for finite compositions of `j ⊓ k i` for arbitrary nuclei `j` and `k`
(`lem:delta-gamma`), without assuming Scott continuity. -/
theorem compList_inf_le {I : Type w} (j : Nucleus L) (k : I → Nucleus L) (s : List I) :
    compList (fun i ↦ ofNucleus (j ⊓ k i)) s ≤ ofNucleus j ∧
      compList (fun i ↦ ofNucleus (j ⊓ k i)) s ≤ compList (fun i ↦ ofNucleus (k i)) s := by
  refine ⟨compList_le_of_le (fun i ↦ ofNucleus (j ⊓ k i)) j (fun _ _ ↦ inf_le_left) s, fun x ↦ ?_⟩
  induction s generalizing x with
  | nil => simp
  | cons i s ih =>
    have h1 : (j ⊓ k i) x ≤ k i x := inf_le_right
    calc compList (fun a ↦ ofNucleus (j ⊓ k a)) (i :: s) x
        = compList (fun a ↦ ofNucleus (j ⊓ k a)) s ((j ⊓ k i) x) := by simp
      _ ≤ compList (fun a ↦ ofNucleus (j ⊓ k a)) s (k i x) :=
          (compList (fun a ↦ ofNucleus (j ⊓ k a)) s).monotone h1
      _ ≤ compList (fun a ↦ ofNucleus (k a)) s (k i x) := ih (k i x)
      _ = compList (fun a ↦ ofNucleus (k a)) (i :: s) x := by simp

end SemilatticeInf

end Prenucleus

end PrenucleusSection

section ScottNucleusSection

/-- A small-Scott-continuous nucleus on a `SmallJoinFrame.{v, w} L` (wrapping Mathlib's
`Nucleus L` with `IsSmallScottContinuous`). -/
structure ScottNucleus (L : Type v) [SmallJoinFrame.{v, w} L] extends Nucleus L where
  /-- Small Scott continuity: preserves `famSup` of `Type w`-indexed small-directed families. -/
  scottContinuous' : IsSmallScottContinuous.{v, v, w} toFun

namespace ScottNucleus

variable {L : Type v} [SmallJoinFrame.{v, w} L]

instance instFunLike : FunLike (ScottNucleus.{v, w} L) L L where
  coe j := j.toFun
  coe_injective f g h := by
    cases f with | mk fn hf =>
    cases g with | mk gn hg =>
    congr 1
    exact DFunLike.coe_injective h

@[simp]
lemma toFun_eq_coe (j : ScottNucleus.{v, w} L) : j.toFun = j := rfl

@[simp]
lemma coe_toNucleus (j : ScottNucleus.{v, w} L) : ⇑j.toNucleus = j := rfl

@[simp]
lemma coe_mk (n : Nucleus L) (h) : ⇑(mk n h : ScottNucleus.{v, w} L) = n := rfl

@[ext]
theorem ext {j k : ScottNucleus.{v, w} L} (h : ∀ x, j x = k x) : j = k :=
  DFunLike.ext j k h

lemma toNucleus_injective : Function.Injective (toNucleus : ScottNucleus.{v, w} L → Nucleus L) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- View a `ScottNucleus` as a `Prenucleus`. -/
def toPrenucleus (j : ScottNucleus.{v, w} L) : Prenucleus L :=
  Prenucleus.ofNucleus j.toNucleus

@[simp]
lemma toPrenucleus_apply (j : ScottNucleus.{v, w} L) (x : L) :
    j.toPrenucleus x = j x := by
  rw [toPrenucleus, Prenucleus.ofNucleus_apply, coe_toNucleus]

/-- Inflationarity `x ≤ j x`. -/
theorem le_apply (j : ScottNucleus.{v, w} L) (x : L) : x ≤ j x :=
  j.toNucleus.le_apply

/-- Idempotency `j (j x) = j x`. -/
@[simp]
theorem idempotent (j : ScottNucleus.{v, w} L) (x : L) : j (j x) = j x :=
  j.toNucleus.idempotent x

/-- Binary meet preservation `j (x ⊓ y) = j x ⊓ j y`. -/
@[simp]
theorem map_inf (j : ScottNucleus.{v, w} L) (x y : L) : j (x ⊓ y) = j x ⊓ j y :=
  j.toNucleus.map_inf

/-- Top preservation `j ⊤ = ⊤`. -/
@[simp]
theorem map_top (j : ScottNucleus.{v, w} L) : j ⊤ = ⊤ :=
  TopHomClass.map_top j.toNucleus

/-- Monotonicity of a `ScottNucleus`. -/
theorem monotone (j : ScottNucleus.{v, w} L) : Monotone j :=
  j.toNucleus.monotone

/-- Small Scott continuity of a `ScottNucleus`. -/
theorem scottContinuous (j : ScottNucleus.{v, w} L) : IsSmallScottContinuous.{v, v, w} j :=
  j.scottContinuous'

/-- Partial order inherited pointwise from `Nucleus L`. -/
instance instPartialOrder : PartialOrder (ScottNucleus.{v, w} L) :=
  .lift (⇑) DFunLike.coe_injective

@[simp, norm_cast]
lemma coe_le_coe {j k : ScottNucleus.{v, w} L} : ⇑j ≤ ⇑k ↔ j ≤ k := Iff.rfl

@[simp]
lemma toNucleus_le_toNucleus {j k : ScottNucleus.{v, w} L} :
    j.toNucleus ≤ k.toNucleus ↔ j ≤ k := Iff.rfl

/-- Pointwise characterization of the order on `ScottNucleus`. -/
lemma le_iff {j k : ScottNucleus.{v, w} L} : j ≤ k ↔ ∀ x, j x ≤ k x := Iff.rfl

/-- Meet-semilattice structure on `ScottNucleus.{v, w} L`. -/
instance instSemilatticeInf : SemilatticeInf (ScottNucleus.{v, w} L) where
  __ := instPartialOrder
  inf j k :=
    { toNucleus := j.toNucleus ⊓ k.toNucleus
      scottContinuous' := by
        rw [isSmallScottContinuous_iff]
        intro I d hd
        change j (famSup d) ⊓ k (famSup d) = famSup (fun i ↦ j (d i) ⊓ k (d i))
        rw [j.scottContinuous d hd, k.scottContinuous d hd, SmallJoinFrame.famSup_inf_eq]
        refine le_antisymm ?_ ?_
        · refine SmallJoinFrame.famSup_le _ fun i ↦ ?_
          rw [SmallJoinFrame.inf_famSup_eq]
          refine SmallJoinFrame.famSup_le _ fun m ↦ ?_
          obtain ⟨o, hio, hmo⟩ := hd.2 i m
          exact SmallJoinFrame.le_famSup_of_le (fun a ↦ j (d a) ⊓ k (d a)) o
            (inf_le_inf (j.monotone hio) (k.monotone hmo))
        · refine SmallJoinFrame.famSup_le _ fun i ↦ ?_
          rw [← SmallJoinFrame.famSup_inf_eq]
          exact inf_le_inf
            (SmallJoinFrame.le_famSup (fun a ↦ j (d a)) i)
            (SmallJoinFrame.le_famSup (fun a ↦ k (d a)) i) }
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ hjk hjl x := le_inf (hjk x) (hjl x)

@[simp]
lemma inf_apply (j k : ScottNucleus.{v, w} L) (x : L) : (j ⊓ k) x = j x ⊓ k x := rfl

/-- Bottom `ScottNucleus` (the identity map). -/
instance instOrderBot : OrderBot (ScottNucleus.{v, w} L) where
  bot :=
    { toNucleus := ⊥
      scottContinuous' := isSmallScottContinuous_id }
  bot_le j x := j.le_apply x

@[simp]
lemma bot_apply (x : L) : (⊥ : ScottNucleus.{v, w} L) x = x := rfl

/-- Top `ScottNucleus` (the constant map `x ↦ ⊤`). -/
instance instOrderTop : OrderTop (ScottNucleus.{v, w} L) where
  top :=
    { toNucleus := ⊤
      scottContinuous' := isSmallScottContinuous_const ⊤ }
  le_top _ _ := le_top

@[simp]
lemma top_apply (x : L) : (⊤ : ScottNucleus.{v, w} L) x = ⊤ := rfl

/-- Iterated composition `compList k s : Prenucleus L` for a family `k : I → ScottNucleus L`. -/
def compList {I : Type w} (k : I → ScottNucleus.{v, w} L) (s : List I) : Prenucleus L :=
  Prenucleus.compList (fun i ↦ (k i).toPrenucleus) s

lemma compList_def {I : Type w} (k : I → ScottNucleus.{v, w} L) (s : List I) :
    compList k s = Prenucleus.compList (fun i ↦ (k i).toPrenucleus) s := by
  rw [compList]

@[simp]
lemma compList_nil {I : Type w} (k : I → ScottNucleus.{v, w} L) :
    compList k [] = Prenucleus.id L := by
  rw [compList_def, Prenucleus.compList_nil]

@[simp]
lemma compList_cons {I : Type w} (k : I → ScottNucleus.{v, w} L) (i : I) (s : List I) :
    compList k (i :: s) = (compList k s).comp (k i).toPrenucleus := by
  rw [compList_def, Prenucleus.compList_cons, ← compList_def]

@[simp]
lemma compList_append {I : Type w} (k : I → ScottNucleus.{v, w} L) (s t : List I) :
    compList k (s ++ t) = (compList k t).comp (compList k s) := by
  rw [compList_def, Prenucleus.compList_append, ← compList_def, ← compList_def]

/-- Every finite composition of a family of Scott continuous nuclei is small Scott continuous. -/
theorem compList_isSmallScottContinuous {I : Type w} (k : I → ScottNucleus.{v, w} L)
    (s : List I) : IsSmallScottContinuous.{v, v, w} ⇑(compList k s) := by
  induction s with
  | nil =>
    have hfun : ⇑(compList k []) = (id : L → L) := by
      funext x
      simp
    rw [hfun]
    exact isSmallScottContinuous_id
  | cons i s ih =>
    have hfun : ⇑(compList k (i :: s)) = ⇑(compList k s) ∘ ⇑(k i) := by
      funext x
      simp
    rw [hfun]
    exact ih.comp (k i).scottContinuous

/-- The family of finite compositions of Scott continuous nuclei is small-directed. -/
theorem isSmallDirected_compList {I : Type w} (k : I → ScottNucleus.{v, w} L) :
    IsSmallDirected (compList k) :=
  Prenucleus.isSmallDirected_compList (fun i ↦ (k i).toPrenucleus)

/-- Upper-bound invariance of finite compositions. -/
theorem compList_le {I : Type w} (k : I → ScottNucleus.{v, w} L) {j : ScottNucleus.{v, w} L}
    (hj : ∀ i, k i ≤ j) (s : List I) :
    compList k s ≤ j.toPrenucleus :=
  Prenucleus.compList_le_of_le (fun i ↦ (k i).toPrenucleus) j.toNucleus hj s

/-- Lower-bound inequality `compList (j ⊓ k ·) s ≤ j` and `compList (j ⊓ k ·) s ≤ compList k s`. -/
theorem compList_inf_le {I : Type w} (j : ScottNucleus.{v, w} L)
    (k : I → ScottNucleus.{v, w} L) (s : List I) (x : L) :
    compList (fun i ↦ j ⊓ k i) s x ≤ j x ∧
      compList (fun i ↦ j ⊓ k i) s x ≤ compList k s x := by
  have h := Prenucleus.compList_inf_le j.toNucleus (fun i ↦ (k i).toNucleus) s
  exact ⟨h.1 x, h.2 x⟩

/-- `Type w`-indexed join of Scott continuous nuclei constructed predicatively via finite
compositions `List I`. -/
def famSupNucleus {I : Type w} (k : I → ScottNucleus.{v, w} L) : ScottNucleus.{v, w} L where
  toFun x := famSup (fun s : List I ↦ compList k s x)
  map_inf' x y := by
    refine le_antisymm ?_ ?_
    · refine SmallJoinFrame.famSup_le _ fun s ↦ ?_
      rw [(compList k s).map_inf]
      exact inf_le_inf
        (SmallJoinFrame.le_famSup (fun t : List I ↦ compList k t x) s)
        (SmallJoinFrame.le_famSup (fun t : List I ↦ compList k t y) s)
    · rw [SmallJoinFrame.famSup_inf_eq]
      refine SmallJoinFrame.famSup_le _ fun s ↦ ?_
      rw [SmallJoinFrame.inf_famSup_eq]
      refine SmallJoinFrame.famSup_le _ fun t ↦ ?_
      obtain ⟨u, hsu, htu⟩ := (isSmallDirected_compList k).2 s t
      refine SmallJoinFrame.le_famSup_of_le (fun w : List I ↦ compList k w (x ⊓ y)) u ?_
      rw [(compList k u).map_inf]
      exact inf_le_inf (hsu x) (htu y)
  le_apply' x :=
    SmallJoinFrame.le_famSup_of_le (fun s : List I ↦ compList k s x) [] (by simp)
  idempotent' x := by
    refine SmallJoinFrame.famSup_le _ fun s ↦ ?_
    rw [compList_isSmallScottContinuous k s _ (by
      have hdir := isSmallDirected_compList k
      exact ⟨hdir.1, fun a b ↦ by
        obtain ⟨c, hac, hbc⟩ := hdir.2 a b
        exact ⟨c, hac x, hbc x⟩⟩)]
    refine SmallJoinFrame.famSup_le _ fun t ↦ ?_
    exact SmallJoinFrame.le_famSup_of_le (fun w : List I ↦ compList k w x) (t ++ s) (by
      rw [compList_append, Prenucleus.comp_apply])
  scottContinuous' := fun J d hd ↦ by
    have hcomp : ∀ s : List I,
        compList k s (famSup d) = famSup (fun j : J ↦ compList k s (d j)) :=
      fun s ↦ compList_isSmallScottContinuous k s d hd
    simp_rw [hcomp]
    exact SmallJoinFrame.famSup_comm (fun s j ↦ compList k s (d j))

@[simp]
lemma famSupNucleus_apply {I : Type w} (k : I → ScottNucleus.{v, w} L) (x : L) :
    famSupNucleus k x = famSup (fun s : List I ↦ compList k s x) := by
  rw [famSupNucleus]
  rfl

lemma le_famSupNucleus {I : Type w} (k : I → ScottNucleus.{v, w} L) (i : I) :
    k i ≤ famSupNucleus k := fun x ↦
  SmallJoinFrame.le_famSup_of_le (fun s : List I ↦ compList k s x) [i] (by simp)

lemma famSupNucleus_le {I : Type w} (k : I → ScottNucleus.{v, w} L) {j : ScottNucleus.{v, w} L}
    (hj : ∀ i, k i ≤ j) : famSupNucleus k ≤ j := fun x ↦
  SmallJoinFrame.famSup_le _ fun s ↦ compList_le k hj s x

private lemma inf_compList_le {L : Type v} [SmallJoinFrame.{v, w} L]
    (j : ScottNucleus.{v, w} L) {I : Type w} (k : I → ScottNucleus.{v, w} L) (s : List I) :
    ∀ x : L, j x ⊓ compList k s x ≤ compList (fun i ↦ j ⊓ k i) s x := by
  induction s with
  | nil =>
    intro x
    simp only [compList_nil, Prenucleus.id_apply]
    exact inf_le_right
  | cons i s ih =>
    intro x
    let y := j x ⊓ k i x
    have hxy : x ≤ y := le_inf (j.le_apply x) ((k i).le_apply x)
    have hjxy : j x ≤ j y := j.monotone hxy
    have hks : compList k s y = compList k s (j x) ⊓ compList k s (k i x) :=
      (compList k s).map_inf (j x) (k i x)
    calc j x ⊓ compList k (i :: s) x
        = j x ⊓ compList k s (k i x) := by simp
      _ = (j x ⊓ compList k s (j x)) ⊓ compList k s (k i x) := by
          rw [inf_eq_left.mpr ((compList k s).le_apply (j x))]
      _ = j x ⊓ (compList k s (j x) ⊓ compList k s (k i x)) := inf_assoc ..
      _ = j x ⊓ compList k s y := by rw [hks]
      _ ≤ j y ⊓ compList k s y := inf_le_inf_right (compList k s y) hjxy
      _ ≤ compList (fun a ↦ j ⊓ k a) s y := ih y
      _ = compList (fun a ↦ j ⊓ k a) (i :: s) x := by simp [y]

/-- Distributivity law `j ⊓ famSupNucleus k = famSupNucleus (fun i ↦ j ⊓ k i)` in
`ScottNucleus.{v, w} L`, proved directly via `inf_compList_le` without impredicative nuclei. -/
theorem inf_famSupNucleus_eq (j : ScottNucleus.{v, w} L)
    {I : Type w} (k : I → ScottNucleus.{v, w} L) :
    j ⊓ famSupNucleus k = famSupNucleus (fun i ↦ j ⊓ k i) := by
  refine le_antisymm ?_ ?_
  · intro x
    rw [inf_apply, famSupNucleus_apply, famSupNucleus_apply, SmallJoinFrame.inf_famSup_eq]
    exact SmallJoinFrame.famSup_le _ fun s ↦
      SmallJoinFrame.le_famSup_of_le _ s (inf_compList_le j k s x)
  · exact le_inf (famSupNucleus_le _ fun _ ↦ inf_le_left)
      (famSupNucleus_le _ fun i ↦ inf_le_right.trans (le_famSupNucleus k i))

/-- Equality `j x ⊓ compList k s x = compList (fun i ↦ j ⊓ k i) s x`. -/
theorem inf_compList_eq (j : ScottNucleus.{v, w} L)
    {I : Type w} (k : I → ScottNucleus.{v, w} L) (s : List I) (x : L) :
    j x ⊓ compList k s x = compList (fun i ↦ j ⊓ k i) s x :=
  le_antisymm (inf_compList_le j k s x)
    (le_inf (compList_inf_le j k s x).1 (compList_inf_le j k s x).2)

/-- `FamSup.{v, w}` on `ScottNucleus.{v, w} L` given by `famSupNucleus`. -/
instance instFamSup : FamSup.{v, w} (ScottNucleus.{v, w} L) where
  famSup := famSupNucleus

/-- `SmallJoinFrame.{v, w}` instance on `ScottNucleus.{v, w} L`. -/
instance instSmallJoinFrame : SmallJoinFrame.{v, w} (ScottNucleus.{v, w} L) where
  __ := instSemilatticeInf
  __ := instOrderTop
  __ := instOrderBot
  __ := instFamSup
  sup a b := famSup (fun c : ULift.{w} Bool ↦ if c.down then a else b)
  le_sup_left a b := le_famSupNucleus (fun c : ULift.{w} Bool ↦ if c.down then a else b) ⟨true⟩
  le_sup_right a b := le_famSupNucleus (fun c : ULift.{w} Bool ↦ if c.down then a else b) ⟨false⟩
  sup_le a b c ha hb := famSupNucleus_le _ fun ⟨d⟩ ↦ by cases d <;> assumption
  le_famSup' k i := le_famSupNucleus k i
  famSup_le' k _ h := famSupNucleus_le k h
  inf_famSup_eq' j k := inf_famSupNucleus_eq j k

@[simp]
lemma famSup_apply {I : Type w} (k : I → ScottNucleus.{v, w} L) (x : L) :
    (famSup k : ScottNucleus.{v, w} L) x = famSup (fun s : List I ↦ compList k s x) :=
  famSupNucleus_apply k x

/-- Join of a small-directed family of Scott continuous nuclei is computed pointwise. -/
theorem directed_famSup_apply {I : Type w} (k : I → ScottNucleus.{v, w} L)
    (hk : IsSmallDirected k) (x : L) :
    (famSup k : ScottNucleus.{v, w} L) x = famSup (fun i : I ↦ k i x) := by
  let g : Nucleus L :=
    { toFun := fun u ↦ famSup (fun i : I ↦ k i u)
      map_inf' := fun u v ↦ by
        refine le_antisymm ?_ ?_
        · refine SmallJoinFrame.famSup_le _ fun i ↦ ?_
          rw [(k i).map_inf]
          exact inf_le_inf
            (SmallJoinFrame.le_famSup (fun a : I ↦ k a u) i)
            (SmallJoinFrame.le_famSup (fun a : I ↦ k a v) i)
        · rw [SmallJoinFrame.famSup_inf_eq]
          refine SmallJoinFrame.famSup_le _ fun i ↦ ?_
          rw [SmallJoinFrame.inf_famSup_eq]
          refine SmallJoinFrame.famSup_le _ fun j ↦ ?_
          obtain ⟨o, hio, hjo⟩ := hk.2 i j
          refine SmallJoinFrame.le_famSup_of_le (fun a : I ↦ k a (u ⊓ v)) o ?_
          rw [(k o).map_inf]
          exact inf_le_inf (hio u) (hjo v)
      le_apply' := fun u ↦ by
        obtain ⟨i₀⟩ := hk.1
        exact SmallJoinFrame.le_famSup_of_le (fun i : I ↦ k i u) i₀ ((k i₀).le_apply u)
      idempotent' := fun u ↦ by
        refine SmallJoinFrame.famSup_le _ fun i ↦ ?_
        have hd : IsSmallDirected (fun j : I ↦ k j u) := ⟨hk.1, fun a b ↦ by
          obtain ⟨c, hac, hbc⟩ := hk.2 a b
          exact ⟨c, hac u, hbc u⟩⟩
        rw [(k i).scottContinuous _ hd]
        refine SmallJoinFrame.famSup_le _ fun j ↦ ?_
        obtain ⟨o, hio, hjo⟩ := hk.2 i j
        refine SmallJoinFrame.le_famSup_of_le (fun a : I ↦ k a u) o ?_
        calc k i (k j u) ≤ k o (k j u) := hio (k j u)
          _ ≤ k o (k o u) := (k o).monotone (hjo u)
          _ = k o u := (k o).idempotent u }
  let gsc : ScottNucleus.{v, w} L :=
    { toNucleus := g
      scottContinuous' := fun J d hd ↦ by
        have hcomp : ∀ i : I, k i (famSup d) = famSup (fun j : J ↦ k i (d j)) :=
          fun i ↦ (k i).scottContinuous d hd
        change famSup (fun i : I ↦ k i (famSup d)) =
          famSup (fun j : J ↦ famSup (fun i : I ↦ k i (d j)))
        simp_rw [hcomp]
        exact SmallJoinFrame.famSup_comm (fun i j ↦ k i (d j)) }
  have hle : famSup k ≤ gsc :=
    SmallJoinFrame.famSup_le k fun i u ↦
      SmallJoinFrame.le_famSup (fun a : I ↦ k a u) i
  have hge : gsc ≤ famSup k := fun u ↦
    SmallJoinFrame.famSup_le _ fun i ↦
      SmallJoinFrame.le_famSup k i u
  exact DFunLike.congr_fun (le_antisymm hle hge) x

/-- Pointwise inequality in `ScottNucleus` for a spectral frame reduces to basic inequality on
compact opens. -/
theorem le_iff_forall_compact [IsSmallSpectral.{v, w} L] {j k : ScottNucleus.{v, w} L} :
    j ≤ k ↔ ∀ c : SmallCompactOpens.{v, w} L, j c.1 ≤ k c.1 := by
  refine ⟨fun h c ↦ h c.1, fun h u ↦ ?_⟩
  obtain ⟨I, f, hcmp, hdir, heq⟩ := IsSmallSpectral.eq_famSup_compact u
  rw [heq, j.scottContinuous f hdir, k.scottContinuous f hdir]
  exact SmallJoinFrame.famSup_mono fun i ↦ h ⟨f i, hcmp i⟩

/-- Local smallness of `ScottNucleus.{v, w} L` when `L` is spectral and locally small. -/
theorem small_le [IsSmallSpectral.{v, w} L]
    (hloc : ∀ x y : L, Small.{w} (PLift (x ≤ y)))
    (j k : ScottNucleus.{v, w} L) :
    Small.{w} (PLift (j ≤ k)) := by
  let _ : Small.{w} (SmallCompactOpens.{v, w} L) := IsSmallSpectral.small_compactOpens
  let _ : ∀ c : SmallCompactOpens.{v, w} L, Small.{w} (PLift (j c.1 ≤ k c.1)) :=
    fun c ↦ hloc (j c.1) (k c.1)
  let _ : Small.{w} (∀ c : SmallCompactOpens.{v, w} L, PLift (j c.1 ≤ k c.1)) := inferInstance
  let f : PLift (j ≤ k) → (∀ c : SmallCompactOpens.{v, w} L, PLift (j c.1 ≤ k c.1)) :=
    fun h c ↦ ⟨le_iff_forall_compact.mp h.down c⟩
  refine small_of_injective (f := f) fun a b _ ↦ ?_
  cases a; cases b; rfl

end ScottNucleus

/-- The patch frame `𝒪(Patch(X))` of a frame `L`: the `SmallJoinFrame` of small Scott continuous
nuclei on `L`. -/
abbrev PatchFrame (L : Type v) [SmallJoinFrame.{v, w} L] : Type v :=
  ScottNucleus.{v, w} L

end ScottNucleusSection

end Papers.arxiv_2402_03134
