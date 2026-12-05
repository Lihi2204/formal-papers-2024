module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Andrews, Steffen Lempp, Alberto
   Marcone, Joseph S. Miller, Manlio Valenti, "A jump operator on the Weihrauch degrees",
   arXiv:2402.13163, https://arxiv.org/abs/2402.13163v2, DOI:
   https://doi.org/10.1177/22113568241309768. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13163.DegreeLattice
public import Papers.arxiv_2402_13163.ComputableEnum

/-!
# Totalization Operator, Non-Cylinder Criterion, and the Lower Cone of `idBaire`

This module develops the total continuation (totalization) operator $\mathsf{T}f$, its monotonicity
under reductions witnessed by total Type-2 computable functionals, its non-invariance on Weihrauch
degrees, the non-cylinder theorem for strict strong totalizations, and the Medvedev-style lower
cone and minimal-cover structure below `Weihrauch.Problem.idBaire` under standard Lean axioms for
Andrews, Lempp, Marcone, Miller, and Valenti, *A jump operator on the Weihrauch degrees*
(`arXiv:2402.13163v2`):

- Total continuation `totalize` on arbitrary represented spaces, idempotence `totalize_totalize`,
  equivalence `weihrauchEquiv_totalize_emptyProblem` on Baire space versus failure on represented
  codomains without computable names, monotonicity `weihrauchReducible_totalize_of_total_baire`
  under total functionals, and the degree-non-invariance counterexample
  `exists_weihrauchEquiv_not_weihrauchEquiv_totalize`.
- Non-cylinder theorem `not_isCylinder_totalize_of_strongWeihrauchStrictLt`: whenever
  $f <_{\mathrm{sW}} \mathsf{T}f$ on Baire space, $\mathsf{T}f$ is not a cylinder.
- Uniform computability characterization `weihrauchReducible_idBaire_iff_exists_isPartialRealizer`,
  Medvedev characterization `weihrauchReducible_restrictDom_idBaire_iff`, lower-cone representation
  `weihrauchReducible_idBaire_iff_weihrauchEquiv_restrictDom` and
  `weihrauchReducible_idBaire_iff_exists_restrictDom`, non-computable streams
  `noncomputableStreams`, strict intermediate problem
  `weihrauchStrictLt_restrictDom_noncomputableStreams_idBaire`, and the minimal-cover theorem
  `eq_or_eq_of_restrictDom_noncomputableStreams_le_le_idBaire`.

## Main declarations

- `Papers.arxiv_2402_13163.totalize`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_totalize_emptyProblem`,
  `Papers.arxiv_2402_13163.weihrauchReducible_totalize_of_total_baire`,
  `Papers.arxiv_2402_13163.exists_weihrauchEquiv_not_weihrauchEquiv_totalize`.
- `Papers.arxiv_2402_13163.not_isCylinder_totalize_of_strongWeihrauchStrictLt`,
  `Papers.arxiv_2402_13163.not_isCylinder_totalize_of_weihrauchStrictLt`.
- `Papers.arxiv_2402_13163.noncomputableStreams`,
  `Papers.arxiv_2402_13163.weihrauchReducible_idBaire_iff_weihrauchEquiv_restrictDom`,
  `Papers.arxiv_2402_13163.weihrauchReducible_idBaire_iff_exists_restrictDom`,
  `Papers.arxiv_2402_13163.eq_or_eq_of_restrictDom_noncomputableStreams_le_le_idBaire`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`):
  - Section 2 (`\label{sec:background}`, lines 320–333) and Section 3 (lines 488–493): total
    continuation $\mathsf{T}f$, represented-space codomain remark, and non-degree-invariance
    counterexample.
  - Section 3, Proposition 3.8 (lines 649–669): $\mathsf{T}f$ is not a cylinder whenever
    $f <_{\mathrm{sW}} \mathsf{T}f$.
  - Section 3 (lines 1004–1024) and Section 4 (lines 1484–1486): lower cone of
    $\mathrm{id}_{\mathbb{N}^\mathbb{N}}$ via domain restrictions $\mathrm{id}|_A$, strict
    intermediate problem $\emptyset <_{\mathrm{W}} h <_{\mathrm{W}} \mathrm{id}$, and
    $\mathrm{id}$ as a minimal cover above $\mathrm{id}|_{\{p \mid p \text{ non-computable}\}}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section Totalize

/-- Total continuation (totalization) $\mathsf{T}f$ of a computational problem
$f : \mathrm{Problem}\ X\ Y$: agrees with $f(x)$ on $x \in \mathrm{dom}(f)$ and accepts every
element of $Y$ outside $\mathrm{dom}(f)$. -/
def totalize {X Y : Type*} (f : Problem X Y) : Problem X Y :=
  ⟨f.ρX, f.ρY, ⟨fun x ↦ {y : Y | x ∈ f.dom → y ∈ f.toMultifunction x}⟩⟩

/-- Definitional equality for `totalize`. -/
theorem totalize_def {X Y : Type*} (f : Problem X Y) :
    totalize f = ⟨f.ρX, f.ρY, ⟨fun x ↦ {y : Y | x ∈ f.dom → y ∈ f.toMultifunction x}⟩⟩ := by
  rfl

/-- Input representation of `totalize f`. -/
@[simp, grind =] theorem totalize_ρX {X Y : Type*} (f : Problem X Y) :
    (totalize f).ρX = f.ρX := by rfl

/-- Output representation of `totalize f`. -/
@[simp, grind =] theorem totalize_ρY {X Y : Type*} (f : Problem X Y) :
    (totalize f).ρY = f.ρY := by rfl

/-- Membership characterization for `(totalize f).toMultifunction x`. -/
@[grind =] theorem mem_totalize_toMultifunction_iff {X Y : Type*} {f : Problem X Y}
    {x : X} {y : Y} :
    y ∈ (totalize f).toMultifunction x ↔ (x ∈ f.dom → y ∈ f.toMultifunction x) := Iff.rfl

/-- On inputs in `f.dom`, `(totalize f).toMultifunction x` coincides with `f.toMultifunction x`. -/
theorem totalize_toMultifunction_of_mem_dom {X Y : Type*} {f : Problem X Y} {x : X}
    (hx : x ∈ f.dom) : (totalize f).toMultifunction x = f.toMultifunction x := by
  ext y
  rw [mem_totalize_toMultifunction_iff]
  exact ⟨fun h ↦ h hx, fun hy _ ↦ hy⟩

/-- Outside `f.dom`, `(totalize f).toMultifunction x` equals `Set.univ`. -/
theorem totalize_toMultifunction_of_notMem_dom {X Y : Type*} {f : Problem X Y} {x : X}
    (hx : x ∉ f.dom) : (totalize f).toMultifunction x = Set.univ := by
  ext y
  rw [mem_totalize_toMultifunction_iff]
  exact ⟨fun _ ↦ Set.mem_univ y, fun _ hx' ↦ (hx hx').elim⟩

/-- Whenever `Y` is nonempty, `(totalize f).toMultifunction.dom` is `Set.univ`. -/
@[simp, grind =] theorem totalize_toMultifunction_dom {X Y : Type*} [Nonempty Y]
    (f : Problem X Y) : (totalize f).toMultifunction.dom = Set.univ := by
  ext x
  simp only [Multifunction.mem_dom_iff, Set.mem_univ, iff_true]
  classical
  by_cases hx : x ∈ f.dom
  · rw [totalize_toMultifunction_of_mem_dom hx]; exact hx
  · rw [totalize_toMultifunction_of_notMem_dom hx]; exact Set.univ_nonempty

/-- Whenever `Y` is nonempty, `(totalize f).dom` is `Set.univ`. -/
@[grind =] theorem totalize_dom {X Y : Type*} [Nonempty Y] (f : Problem X Y) :
    (totalize f).dom = Set.univ :=
  totalize_toMultifunction_dom f

/-- Whenever `Y` is nonempty, `(totalize f).realizerDom` coincides with `f.ρX.dom`. -/
@[simp, grind =] theorem totalize_realizerDom {X Y : Type*} [Nonempty Y] (f : Problem X Y) :
    (totalize f).realizerDom = f.ρX.dom := by
  ext p
  simp [Problem.mem_realizerDom_iff, Representation.isName_iff_mem, Problem.dom_eq,
    Representation.mem_dom_iff]

/-- Any problem whose input domain is already `Set.univ` is fixed by `totalize`. -/
theorem totalize_eq_self_of_dom_eq_univ {X Y : Type*} {f : Problem X Y}
    (hf : f.dom = Set.univ) : totalize f = f := by
  refine Problem.ext rfl rfl (Multifunction.ext fun x y ↦ ?_)
  have hx : x ∈ f.dom := by rw [hf]; trivial
  rw [totalize_toMultifunction_of_mem_dom hx]

/-- `totalize` fixes `Problem.idBaire`. -/
@[simp, grind =] theorem totalize_idBaire : totalize Problem.idBaire = Problem.idBaire :=
  totalize_eq_self_of_dom_eq_univ Problem.idBaire_dom

/-- Idempotence of `totalize` on problems with nonempty codomain. -/
@[simp, grind =] theorem totalize_totalize {X Y : Type*} [Nonempty Y] (f : Problem X Y) :
    totalize (totalize f) = totalize f :=
  totalize_eq_self_of_dom_eq_univ (totalize_dom f)

/-- Every computational problem strongly Weihrauch reduces to its totalization:
$f \le_{\mathrm{sW}} \mathsf{T}f$. -/
theorem strongWeihrauchReducible_totalize {X Y : Type*} (f : Problem X Y) :
    StrongWeihrauchReducible f (totalize f) := by
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
      fun p x hxp hne ↦ ?_⟩
  have hx : x ∈ f.dom := hne
  refine ⟨p, Part.mem_some p, x, hxp, ?_, fun r y hyr hy ↦ ⟨r, Part.mem_some r, y, hyr, ?_⟩⟩
  · rwa [totalize_toMultifunction_of_mem_dom hx]
  · rwa [totalize_toMultifunction_of_mem_dom hx] at hy

/-- Every computational problem Weihrauch reduces to its totalization:
$f \le_{\mathrm{W}} \mathsf{T}f$. -/
theorem weihrauchReducible_totalize {X Y : Type*} (f : Problem X Y) :
    WeihrauchReducible f (totalize f) :=
  (strongWeihrauchReducible_totalize f).weihrauchReducible

/-- Every stream is a valid output of `totalize emptyProblem` on every input. -/
@[simp, grind =] theorem totalize_emptyProblem_toMultifunction (p : ℕ → ℕ) :
    (totalize emptyProblem).toMultifunction p = Set.univ :=
  totalize_toMultifunction_of_notMem_dom (by simp)

/-- `totalize emptyProblem` strongly Weihrauch reduces to `Problem.idBaire`. -/
theorem strongWeihrauchReducible_totalize_emptyProblem_idBaire :
    StrongWeihrauchReducible (totalize emptyProblem) Problem.idBaire := by
  refine (strongWeihrauchReducible_baire_iff (by simp) (by simp)
    Problem.idBaire_ρX Problem.idBaire_ρY).mpr
    ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
      fun p _ ↦ ⟨p, Part.mem_some p, by simp, fun q _ ↦ ⟨q, Part.mem_some q, by simp⟩⟩⟩

/-- Totalizing `emptyProblem` yields a problem Weihrauch equivalent to `Problem.idBaire`:
$\mathsf{T}\emptyset \equiv_{\mathrm{W}} \mathrm{id}_{\mathbb{N}^\mathbb{N}}$. -/
theorem weihrauchEquiv_totalize_emptyProblem :
    WeihrauchEquiv (totalize emptyProblem) Problem.idBaire :=
  ⟨strongWeihrauchReducible_totalize_emptyProblem_idBaire.weihrauchReducible,
    weihrauchReducible_idBaire_of_realizerDom_eq_univ (by simp)⟩

/-- Monotonicity of `totalize` on Baire space under strong Weihrauch reductions witnessed by total
Type-2 computable forward and backward functionals. -/
theorem strongWeihrauchReducible_totalize_of_total_baire
    {f g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire)
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire)
    {Φ Ψ : (ℕ → ℕ) → (ℕ → ℕ)}
    (hΦ : IsType2Computable (fun p ↦ Part.some (Φ p)))
    (hΨ : IsType2Computable (fun q ↦ Part.some (Ψ q)))
    (hred : ∀ p ∈ f.dom, Φ p ∈ g.dom ∧
      ∀ q ∈ g.toMultifunction (Φ p), Ψ q ∈ f.toMultifunction p) :
    StrongWeihrauchReducible (totalize f) (totalize g) := by
  refine (strongWeihrauchReducible_baire_iff (by simp [hfX]) (by simp [hfY])
    (by simp [hgX]) (by simp [hgY])).mpr ⟨fun p ↦ Part.some (Φ p), fun q ↦ Part.some (Ψ q),
      hΦ, hΨ, fun p _ ↦ ⟨Φ p, Part.mem_some _, by simp, fun q hq ↦
        ⟨Ψ q, Part.mem_some _, mem_totalize_toMultifunction_iff.mpr fun hp ↦
          (hred p hp).2 q (mem_totalize_toMultifunction_iff.mp hq (hred p hp).1)⟩⟩⟩

/-- Monotonicity of `totalize` on Baire space under Weihrauch reductions witnessed by total Type-2
computable forward and backward functionals. -/
theorem weihrauchReducible_totalize_of_total_baire
    {f g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire)
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire)
    {Φ Ψ : (ℕ → ℕ) → (ℕ → ℕ)}
    (hΦ : IsType2Computable (fun p ↦ Part.some (Φ p)))
    (hΨ : IsType2Computable (fun pq ↦ Part.some (Ψ pq)))
    (hred : ∀ p ∈ f.dom, Φ p ∈ g.dom ∧
      ∀ q ∈ g.toMultifunction (Φ p), Ψ (pairStream p q) ∈ f.toMultifunction p) :
    WeihrauchReducible (totalize f) (totalize g) := by
  refine (weihrauchReducible_baire_iff (by simp [hfX]) (by simp [hfY])
    (by simp [hgX]) (by simp [hgY])).mpr ⟨fun p ↦ Part.some (Φ p), fun pq ↦ Part.some (Ψ pq),
      hΦ, hΨ, fun p _ ↦ ⟨Φ p, Part.mem_some _, by simp, fun q hq ↦
        ⟨Ψ (pairStream p q), Part.mem_some _, mem_totalize_toMultifunction_iff.mpr fun hp ↦
          (hred p hp).2 q (mem_totalize_toMultifunction_iff.mp hq (hred p hp).1)⟩⟩⟩

end Totalize

section RealizerConeAndCounterexamples

private lemma isPartialRealizer_idBaire_id :
    Problem.idBaire.IsPartialRealizer (PFun.id (ℕ → ℕ)) := by
  rw [Problem.isPartialRealizer_iff]
  intro p x hxp _
  have hxeq : x = p := by simpa using hxp
  rw [hxeq]
  exact ⟨p, Part.mem_some p, p, by simp, by simp⟩

/-- A computational problem strongly Weihrauch reduces to `Problem.idBaire` if and only if it
admits a Type-2 computable partial realizer. -/
theorem strongWeihrauchReducible_idBaire_iff_exists_isPartialRealizer {X Y : Type*}
    {f : Problem X Y} :
    StrongWeihrauchReducible f Problem.idBaire ↔
      ∃ R : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable R ∧ f.IsPartialRealizer R := by
  refine ⟨fun h ↦ ?_, fun ⟨R, hcR, hR⟩ ↦ ?_⟩
  · obtain ⟨H, K, hcH, hcK, hreal⟩ := strongWeihrauchReducible_iff.mp h
    refine ⟨fun p ↦ (H p).bind K, hcK.comp hcH, ?_⟩
    have hid := hreal (PFun.id (ℕ → ℕ)) isPartialRealizer_idBaire_id
    have heq : (fun p ↦ (H p).bind fun hp ↦ (PFun.id (ℕ → ℕ) hp).bind K) =
        fun p ↦ (H p).bind K := funext fun p ↦ Part.ext fun r ↦
      (Part.mem_bind_iff.trans (exists_congr fun hp ↦ and_congr_right fun _ ↦
        Part.mem_bind_iff.trans
          ⟨fun ⟨_, hb, hr⟩ ↦ Part.mem_some_iff.mp hb ▸ hr,
            fun hr ↦ ⟨hp, Part.mem_some hp, hr⟩⟩)).trans Part.mem_bind_iff.symm
    rwa [heq] at hid
  · refine strongWeihrauchReducible_iff_pointwise.mpr
      ⟨R, PFun.id (ℕ → ℕ), hcR, IsType2Computable.id, fun p x hxp hne ↦ ?_⟩
    obtain ⟨q₀, hq₀, y₀, hy₀q, hy₀x⟩ := Problem.isPartialRealizer_iff.mp hR hxp hne
    refine ⟨q₀, hq₀, q₀, by simp, ⟨q₀, by simp⟩, fun r v hvr hvq ↦ ?_⟩
    obtain rfl : v = r := by simpa using hvr
    obtain rfl : v = q₀ := by simpa using hvq
    exact ⟨v, Part.mem_some v, y₀, hy₀q, hy₀x⟩

/-- A computational problem Weihrauch reduces to `Problem.idBaire` if and only if it admits a
Type-2 computable partial realizer. -/
theorem weihrauchReducible_idBaire_iff_exists_isPartialRealizer {X Y : Type*}
    {f : Problem X Y} :
    WeihrauchReducible f Problem.idBaire ↔
      ∃ R : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable R ∧ f.IsPartialRealizer R :=
  (isCylinder_idBaire.weihrauchReducible_iff_strongWeihrauchReducible f).trans
    strongWeihrauchReducible_idBaire_iff_exists_isPartialRealizer

/-- If `f` has a computable name `p₀` in `f.ρX.dom`, `Y` is nonempty, and no element of `Y` admits
a computable `f.ρY`-name, then `totalize f` does not Weihrauch reduce to `Problem.idBaire`. -/
theorem not_weihrauchReducible_totalize_idBaire_of_forall_not_computable_name
    {X Y : Type*} [Nonempty Y] {f : Problem X Y} {p₀ : ℕ → ℕ} {x₀ : X}
    (hp₀ : Computable p₀) (hx₀ : x₀ ∈ f.ρX p₀)
    (hY : ∀ (y : Y) (q : ℕ → ℕ), y ∈ f.ρY q → ¬ Computable q) :
    ¬ WeihrauchReducible (totalize f) Problem.idBaire := by
  intro hred
  obtain ⟨R, hcR, hR⟩ := weihrauchReducible_idBaire_iff_exists_isPartialRealizer.mp hred
  have hne : ((totalize f).toMultifunction x₀).Nonempty := by
    rw [← Multifunction.mem_dom_iff, totalize_toMultifunction_dom]; trivial
  obtain ⟨q, hq, y, hyq, -⟩ := Problem.isPartialRealizer_iff.mp hR hx₀ hne
  exact hY y q hyq (hcR.computable_of_mem hp₀ hq)

private lemma isType2Computable_evalType2_self :
    IsType2Computable (fun p : ℕ → ℕ ↦ evalType2 (p 0) p) := by
  have hdup : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (prependTag (p 0) p)) := by
    have hpre := isType2Computable_precomp
      (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp
    have heq : (fun p : ℕ → ℕ ↦ Part.some fun k ↦ p (k - 1)) =
        fun p : ℕ → ℕ ↦ Part.some (prependTag (p 0) p) := by
      funext p; congr 1; ext (_ | n) <;> simp
    exact heq ▸ hpre
  have hcomp := isType2Computable_univType2.comp hdup
  have heq : (fun p : ℕ → ℕ ↦ (Part.some (prependTag (p 0) p)).bind univType2) =
      fun p : ℕ → ℕ ↦ evalType2 (p 0) p := by
    funext p; simp
  exact heq ▸ hcomp

/-- Totalization is not a Weihrauch degree operation: there exist Baire-space problems `f` and `g`
equipped with `Representation.idBaire` such that `WeihrauchEquiv f g` holds (specifically, a total
computable function and a partial computable function with no total computable extension), yet
`¬ WeihrauchEquiv (totalize f) (totalize g)`. -/
theorem exists_weihrauchEquiv_not_weihrauchEquiv_totalize :
    ∃ f g : Problem (ℕ → ℕ) (ℕ → ℕ),
      f.ρX = Representation.idBaire ∧ f.ρY = Representation.idBaire ∧
      g.ρX = Representation.idBaire ∧ g.ρY = Representation.idBaire ∧
      WeihrauchEquiv f g ∧ ¬ WeihrauchEquiv (totalize f) (totalize g) := by
  let g : Problem (ℕ → ℕ) (ℕ → ℕ) :=
    ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | q ∈ evalType2 (p 0) p}⟩
  refine ⟨Problem.idBaire, g, Problem.idBaire_ρX, Problem.idBaire_ρY,
    ofBaireMulti_ρX _, ofBaireMulti_ρY _, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨e₀, he₀⟩ := exists_evalType2_eq IsType2Computable.id
    have hp₀ : (fun _ : ℕ ↦ e₀) ∈ g.realizerDom := by
      simp [g, he₀, PFun.id]
    exact weihrauchReducible_idBaire_of_mem_realizerDom hp₀ (Computable.const e₀)
  · refine (weihrauchReducible_baire_iff (ofBaireMulti_ρX _) (ofBaireMulti_ρY _)
      Problem.idBaire_ρX Problem.idBaire_ρY).mpr
      ⟨fun p ↦ evalType2 (p 0) p, fun pq ↦ Part.some (sndStream pq),
        isType2Computable_evalType2_self, isType2Computable_sndStream, fun p ⟨q₀, hq₀⟩ ↦ ?_⟩
    have hq₀' : q₀ ∈ evalType2 (p 0) p := by simpa [g] using hq₀
    refine ⟨q₀, hq₀', by simp, fun q hq ↦ ?_⟩
    have hqq₀ : q = q₀ := by simpa using hq
    rw [hqq₀]
    exact ⟨q₀, by simp, by simpa [g] using hq₀'⟩
  · intro heqv
    rw [totalize_idBaire] at heqv
    obtain ⟨R, hcR, hR⟩ := weihrauchReducible_idBaire_iff_exists_isPartialRealizer.mp heqv.2
    have hdom : ∀ e : ℕ, (R (fun _ ↦ e)).Dom := fun e ↦ by
      have hne : ((totalize g).toMultifunction (fun _ ↦ e)).Nonempty := by
        rw [← Multifunction.mem_dom_iff, totalize_toMultifunction_dom]; trivial
      obtain ⟨q, hq, -⟩ := Problem.isPartialRealizer_iff.mp hR
        (by simp [g] : (fun _ : ℕ ↦ e) ∈ (totalize g).ρX (fun _ ↦ e)) hne
      exact Part.dom_iff_mem.mpr ⟨q, hq⟩
    obtain ⟨ψ, hψ, hψ_mem⟩ := hcR.exists_computable₂_mem_const hdom
    have hψ_tot : ∀ e : ℕ, ψ e ∈ (totalize g).toMultifunction (fun _ ↦ e) := fun e ↦ by
      have hne : ((totalize g).toMultifunction (fun _ ↦ e)).Nonempty := by
        rw [← Multifunction.mem_dom_iff, totalize_toMultifunction_dom]; trivial
      obtain ⟨q, hq, y, hyq, hy⟩ := Problem.isPartialRealizer_iff.mp hR
        (by simp [g] : (fun _ : ℕ ↦ e) ∈ (totalize g).ρX (fun _ ↦ e)) hne
      have hyq' : y = q := by simpa [g] using hyq
      rw [hyq'] at hy
      have hqψ : q = ψ e := Part.mem_unique hq (hψ_mem e)
      exact hqψ ▸ hy
    let ψ' : ℕ → ℕ → ℕ := fun e n ↦ ψ e n + 1
    have hψ' : Computable₂ ψ' := (Primrec.succ.to_comp.comp hψ).to₂
    obtain ⟨e₁, he₁⟩ := exists_evalType2_eq (isType2Computable_apply_zero hψ')
    have he₁_dom : (fun _ : ℕ ↦ e₁) ∈ g.dom := ⟨ψ' e₁, by simp [g, he₁]⟩
    have hmem : ψ e₁ ∈ g.toMultifunction (fun _ ↦ e₁) :=
      mem_totalize_toMultifunction_iff.mp (hψ_tot e₁) he₁_dom
    have heq_stream : ψ e₁ = ψ' e₁ := by simpa [g, he₁] using hmem
    have h0 := congrFun heq_stream 0
    dsimp only [ψ'] at h0
    omega

end RealizerConeAndCounterexamples

section NonCylinderTotalize

/-- For any Baire-space problem `f` equipped with `Representation.idBaire` such that
$f <_{\mathrm{sW}} \mathsf{T}f$, the totalization $\mathsf{T}f$ is not a cylinder. -/
theorem not_isCylinder_totalize_of_strongWeihrauchStrictLt
    {f : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire)
    (hlt : StrongWeihrauchStrictLt f (totalize f)) :
    ¬ IsCylinder (totalize f) := by
  intro hcyl
  have hs : StrongWeihrauchReducible (Problem.idBaire.prod (totalize f)) (totalize f) :=
    isCylinder_iff_idBaire_prod_strongWeihrauchReducible.mp hcyl
  obtain ⟨Φ, Ψ, hcΦ, hcΨ, hpt⟩ := strongWeihrauchReducible_iff_pointwise.mp hs
  have hstep : ∀ p' x : ℕ → ℕ, ∃ z ∈ Φ (pairStream p' x),
      ∀ q ∈ (totalize f).toMultifunction z,
        ∃ w ∈ Ψ q, fstStream w = p' ∧ sndStream w ∈ (totalize f).toMultifunction x := by
    intro p' x
    have hne_x : ((totalize f).toMultifunction x).Nonempty := by
      rw [← Multifunction.mem_dom_iff, totalize_toMultifunction_dom]; trivial
    obtain ⟨y₀, hy₀⟩ := hne_x
    obtain ⟨z, hz, u, huz, -, hK⟩ := hpt
      (by simp [hfX] : (p', x) ∈ (Problem.idBaire.prod (totalize f)).ρX (pairStream p' x))
      ⟨(p', y₀), by simp [hy₀]⟩
    have huz' : u = z := by simpa [hfX] using huz
    rw [huz'] at hK
    refine ⟨z, hz, fun q hq ↦ ?_⟩
    obtain ⟨w, hw, py, hpyw, hpy_rel⟩ := hK (by simp [hfY] : q ∈ (totalize f).ρY q) hq
    obtain ⟨hp_eq, hy_rel⟩ : py.1 = p' ∧ py.2 ∈ (totalize f).toMultifunction x := by
      simpa using hpy_rel
    obtain ⟨hp_fst, hy_snd⟩ := Representation.mem_prod_iff.mp hpyw
    rw [← fstStream_eq_evenSubseq] at hp_fst
    rw [← sndStream_eq_oddSubseq] at hy_snd
    have hfst : fstStream w = p' := (by simpa using hp_fst : py.1 = fstStream w).symm.trans hp_eq
    have hsnd : sndStream w = py.2 := (by simpa [hfY] using hy_snd : py.2 = sndStream w).symm
    exact ⟨w, hw, hfst, hsnd ▸ hy_rel⟩
  let p₀ : ℕ → ℕ := fun _ ↦ 0
  have hex_out : ∃ x : ℕ → ℕ, ∃ z ∈ Φ (pairStream p₀ x),
      (∀ q ∈ (totalize f).toMultifunction z,
        ∃ w ∈ Ψ q, fstStream w = p₀ ∧ sndStream w ∈ (totalize f).toMultifunction x) ∧
      z ∉ f.dom := by
    by_contra hall
    push Not at hall
    refine (strongWeihrauchStrictLt_iff.mp hlt).2
      ((strongWeihrauchReducible_baire_iff (by simp [hfX]) (by simp [hfY]) hfX hfY).mpr
        ⟨fun x ↦ Φ (pairStream p₀ x), fun q ↦ (Ψ q).bind fun w ↦ Part.some (sndStream w), ?_,
          isType2Computable_sndStream.comp hcΨ, fun x _ ↦ ?_⟩)
    · have hpair₀ : IsType2Computable (fun x : ℕ → ℕ ↦ Part.some (pairStream p₀ x)) := by
        have hp := (IsType2Computable.const (Computable.const 0)).pair IsType2Computable.id
        have heq : (fun x : ℕ → ℕ ↦ (Part.some p₀).bind fun q₁ ↦
            (PFun.id (ℕ → ℕ) x).map fun q₂ ↦ pairStream q₁ q₂) =
            fun x ↦ Part.some (pairStream p₀ x) :=
          funext fun x ↦ Part.ext fun r ↦ by simp [PFun.id]
        exact heq ▸ hp
      have hcomp := hcΦ.comp hpair₀
      have heq : (fun x : ℕ → ℕ ↦ (Part.some (pairStream p₀ x)).bind Φ) =
          fun x ↦ Φ (pairStream p₀ x) := funext fun x ↦ Part.ext fun r ↦
        Part.mem_bind_iff.trans
          ⟨fun ⟨_, hb, hr⟩ ↦ Part.mem_some_iff.mp hb ▸ hr,
            fun hr ↦ ⟨_, Part.mem_some _, hr⟩⟩
      exact heq ▸ hcomp
    · obtain ⟨z, hz, hΨz⟩ := hstep p₀ x
      have hz_dom : z ∈ f.dom := hall x z hz hΨz
      refine ⟨z, hz, hz_dom, fun q hq ↦ ?_⟩
      obtain ⟨w, hw, -, hsnd⟩ := hΨz q (totalize_toMultifunction_of_mem_dom hz_dom ▸ hq)
      exact ⟨sndStream w, Part.mem_bind_iff.mpr ⟨w, hw, Part.mem_some _⟩, hsnd⟩
  obtain ⟨x, z, -, hΨz, hz_not⟩ := hex_out
  let p₁ : ℕ → ℕ := fun _ ↦ 1
  obtain ⟨z', -, hΨz'⟩ := hstep p₁ x
  have hne_z' : ((totalize f).toMultifunction z').Nonempty := by
    rw [← Multifunction.mem_dom_iff, totalize_toMultifunction_dom]; trivial
  obtain ⟨q₀, hq₀⟩ := hne_z'
  obtain ⟨w₁, hw₁, hfst₁, -⟩ := hΨz' q₀ hq₀
  have hq₀_univ : q₀ ∈ (totalize f).toMultifunction z := by
    rw [totalize_toMultifunction_of_notMem_dom hz_not]; trivial
  obtain ⟨w₀, hw₀, hfst₀, -⟩ := hΨz q₀ hq₀_univ
  have hw_eq : w₀ = w₁ := Part.mem_unique hw₀ hw₁
  have hp_eq : p₀ = p₁ := hfst₀.symm.trans (hw_eq ▸ hfst₁)
  have h01 : (0 : ℕ) = 1 := congrFun hp_eq 0
  omega

/-- Whenever $f <_{\mathrm{W}} \mathsf{T}f$ on Baire space, $\mathsf{T}f$ is not a cylinder. -/
theorem not_isCylinder_totalize_of_weihrauchStrictLt
    {f : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire)
    (hlt : WeihrauchStrictLt f (totalize f)) :
    ¬ IsCylinder (totalize f) :=
  not_isCylinder_totalize_of_strongWeihrauchStrictLt hfX hfY
    (strongWeihrauchStrictLt_iff.mpr
      ⟨strongWeihrauchReducible_totalize f, fun hs ↦ hlt.2 hs.weihrauchReducible⟩)

end NonCylinderTotalize

section LowerConeOfIdBaire

/-- The set of all non-computable streams in Baire space $\mathbb{N}^\mathbb{N}$. -/
def noncomputableStreams : Set (ℕ → ℕ) := {p : ℕ → ℕ | ¬ Computable p}

/-- Definitional equality for `noncomputableStreams`. -/
theorem noncomputableStreams_def :
    noncomputableStreams = {p : ℕ → ℕ | ¬ Computable p} := by rfl

/-- Membership characterization for `noncomputableStreams`. -/
@[simp, grind =] theorem mem_noncomputableStreams_iff {p : ℕ → ℕ} :
    p ∈ noncomputableStreams ↔ ¬ Computable p := Iff.rfl

/-- `noncomputableStreams` is nonempty. -/
theorem noncomputableStreams_nonempty : noncomputableStreams.Nonempty :=
  exists_not_computable_stream

/-- Realizer domain of `restrictDom Problem.idBaire A`. -/
@[simp, grind =] theorem restrictDom_idBaire_realizerDom (A : Set (ℕ → ℕ)) :
    (restrictDom Problem.idBaire A).realizerDom = A := by
  ext p
  simp [Problem.mem_realizerDom_iff, Representation.isName_iff_mem, Problem.dom_eq,
    restrictDom_toMultifunction_dom]

/-- Domain restriction is covariant in the subset: if $A \subseteq B$, then
$f|_A \le_{\mathrm{sW}} f|_B$. -/
theorem strongWeihrauchReducible_restrictDom_mono {X Y : Type*} (f : Problem X Y)
    {A B : Set X} (hAB : A ⊆ B) :
    StrongWeihrauchReducible (restrictDom f A) (restrictDom f B) := by
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
      fun p x hxp ⟨y₀, hy₀m⟩ ↦ ?_⟩
  obtain ⟨hxA, hy₀⟩ := mem_restrictDom_toMultifunction_iff.mp hy₀m
  refine ⟨p, Part.mem_some p, x, by simpa using hxp,
    ⟨y₀, mem_restrictDom_toMultifunction_iff.mpr ⟨hAB hxA, hy₀⟩⟩,
    fun r y hyr hym ↦ ⟨r, Part.mem_some r, y, by simpa using hyr,
      mem_restrictDom_toMultifunction_iff.mpr
        ⟨hxA, (mem_restrictDom_toMultifunction_iff.mp hym).2⟩⟩⟩

/-- Domain restriction is covariant under computable Weihrauch reducibility: if $A \subseteq B$,
then $f|_A \le_{\mathrm{W}} f|_B$. -/
theorem weihrauchReducible_restrictDom_mono {X Y : Type*} (f : Problem X Y)
    {A B : Set X} (hAB : A ⊆ B) :
    WeihrauchReducible (restrictDom f A) (restrictDom f B) :=
  (strongWeihrauchReducible_restrictDom_mono f hAB).weihrauchReducible

/-- Dual Medvedev characterization of Weihrauch reducibility between domain restrictions of
`Problem.idBaire`: $\mathrm{id}|_A \le_{\mathrm{W}} \mathrm{id}|_B$ iff some Type-2 computable
partial operator maps every stream in $A$ into $B$. -/
theorem weihrauchReducible_restrictDom_idBaire_iff {A B : Set (ℕ → ℕ)} :
    WeihrauchReducible (restrictDom Problem.idBaire A) (restrictDom Problem.idBaire B) ↔
      ∃ Φ : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable Φ ∧ ∀ p ∈ A, ∃ q ∈ Φ p, q ∈ B := by
  rw [weihrauchReducible_baire_iff (by simp) (by simp) (by simp) (by simp)]
  refine ⟨fun ⟨Φ, _, hcΦ, _, hpt⟩ ↦ ⟨Φ, hcΦ, fun p hp ↦ ?_⟩, fun ⟨Φ, hcΦ, hΦ⟩ ↦ ?_⟩
  · have hp_dom : p ∈ (restrictDom Problem.idBaire A).dom :=
      ⟨p, mem_restrictDom_toMultifunction_iff.mpr ⟨hp, by simp⟩⟩
    obtain ⟨q, hq, hq_dom, -⟩ := hpt p hp_dom
    exact ⟨q, hq, (by simpa [restrictDom_dom, Problem.idBaire_dom] using hq_dom : q ∈ B)⟩
  · refine ⟨Φ, fun pq ↦ Part.some (fstStream pq), hcΦ, isType2Computable_fstStream, fun p hp ↦ ?_⟩
    have hpA : p ∈ A := by simpa [restrictDom_dom, Problem.idBaire_dom] using hp
    obtain ⟨q, hq, hqB⟩ := hΦ p hpA
    exact ⟨q, hq, ⟨q, mem_restrictDom_toMultifunction_iff.mpr ⟨hqB, by simp⟩⟩,
      fun r _ ↦ ⟨p, by simp, mem_restrictDom_toMultifunction_iff.mpr ⟨hpA, by simp⟩⟩⟩

/-- For every computational problem `h`, restricting `Problem.idBaire` to `h.realizerDom`
Weihrauch reduces to `h`: $\mathrm{id}|_{\mathrm{dom}(h^r)} \le_{\mathrm{W}} h$. -/
theorem weihrauchReducible_restrictDom_idBaire_realizerDom {X Y : Type*} (h : Problem X Y) :
    WeihrauchReducible (restrictDom Problem.idBaire h.realizerDom) h := by
  refine weihrauchReducible_iff_pointwise.mpr
    ⟨PFun.id (ℕ → ℕ), fun pr ↦ Part.some (fstStream pr), IsType2Computable.id,
      isType2Computable_fstStream, fun p q hqp ⟨y₀, hy₀⟩ ↦ ?_⟩
  have hqp' : q = p := by simpa using hqp
  subst hqp'
  have hq_real : q ∈ h.realizerDom := (mem_restrictDom_toMultifunction_iff.mp hy₀).1
  obtain ⟨x, hxp, hne⟩ := (Problem.mem_realizerDom_iff h).mp hq_real
  exact ⟨q, Part.mem_some q, x, hxp, hne,
    fun r _ _ _ ↦ ⟨q, by simp, q, by simp,
      mem_restrictDom_toMultifunction_iff.mpr ⟨hq_real, by simp⟩⟩⟩

/-- A computational problem `h` Weihrauch reduces to `Problem.idBaire` if and only if `h` is
Weihrauch equivalent to `restrictDom Problem.idBaire h.realizerDom`. -/
theorem weihrauchReducible_idBaire_iff_weihrauchEquiv_restrictDom {X Y : Type*}
    {h : Problem X Y} :
    WeihrauchReducible h Problem.idBaire ↔
      WeihrauchEquiv h (restrictDom Problem.idBaire h.realizerDom) := by
  refine ⟨fun hred ↦ ⟨?_, weihrauchReducible_restrictDom_idBaire_realizerDom h⟩,
    fun heqv ↦ heqv.1.trans (weihrauchReducible_restrictDom Problem.idBaire h.realizerDom)⟩
  obtain ⟨R, hcR, hR⟩ := weihrauchReducible_idBaire_iff_exists_isPartialRealizer.mp hred
  refine (strongWeihrauchReducible_iff_pointwise.mpr
    ⟨PFun.id (ℕ → ℕ), R, IsType2Computable.id, hcR, fun p x hxp hne ↦ ?_⟩).weihrauchReducible
  have hp_real : p ∈ h.realizerDom := (Problem.mem_realizerDom_iff h).mpr ⟨x, hxp, hne⟩
  refine ⟨p, Part.mem_some p, p, by simp,
    ⟨p, mem_restrictDom_toMultifunction_iff.mpr ⟨hp_real, by simp⟩⟩, fun r v hvr hvp ↦ ?_⟩
  have hvr' : v = r := by simpa using hvr
  subst hvr'
  have hvp' : v = p := by simpa using (mem_restrictDom_toMultifunction_iff.mp hvp).2
  subst hvp'
  exact Problem.isPartialRealizer_iff.mp hR hxp hne

/-- Lower-cone representation below `Problem.idBaire`: $h \le_{\mathrm{W}} \mathrm{id}$ if and only
if $h \equiv_{\mathrm{W}} \mathrm{id}|_A$ for some subset $A \subseteq \mathbb{N}^\mathbb{N}$. -/
theorem weihrauchReducible_idBaire_iff_exists_restrictDom {X Y : Type*} {h : Problem X Y} :
    WeihrauchReducible h Problem.idBaire ↔
      ∃ A : Set (ℕ → ℕ), WeihrauchEquiv h (restrictDom Problem.idBaire A) :=
  ⟨fun hred ↦ ⟨h.realizerDom, weihrauchReducible_idBaire_iff_weihrauchEquiv_restrictDom.mp hred⟩,
    fun ⟨A, heqv⟩ ↦ heqv.1.trans (weihrauchReducible_restrictDom Problem.idBaire A)⟩

/-- Strict lower-cone representation below `Problem.idBaire`: $h <_{\mathrm{W}} \mathrm{id}$ if and
only if $h \equiv_{\mathrm{W}} \mathrm{id}|_A$ for some subset $A \subseteq \mathbb{N}^\mathbb{N}$
containing no computable stream. -/
theorem weihrauchStrictLt_idBaire_iff_exists_restrictDom {X Y : Type*} {h : Problem X Y} :
    WeihrauchStrictLt h Problem.idBaire ↔
      ∃ A : Set (ℕ → ℕ), A ⊆ noncomputableStreams ∧
        WeihrauchEquiv h (restrictDom Problem.idBaire A) := by
  refine ⟨fun hlt ↦ ⟨h.realizerDom,
      fun p hp ↦ not_computable_of_mem_realizerDom_of_weihrauchStrictLt_idBaire hlt hp,
      weihrauchReducible_idBaire_iff_weihrauchEquiv_restrictDom.mp hlt.1⟩, ?_⟩
  rintro ⟨A, hA, heqv⟩
  refine ⟨heqv.1.trans (weihrauchReducible_restrictDom Problem.idBaire A), fun hid ↦ ?_⟩
  have hidA : WeihrauchReducible Problem.idBaire (restrictDom Problem.idBaire A) :=
    hid.trans heqv.1
  obtain ⟨Φ, hcΦ, hΦ⟩ := weihrauchReducible_restrictDom_idBaire_iff.mp
    ((weihrauchReducible_restrictDom Problem.idBaire Set.univ).trans hidA)
  obtain ⟨q, hq, hqA⟩ := hΦ (fun _ ↦ 0) (Set.mem_univ _)
  exact hA hqA (hcΦ.computable_of_mem (Computable.const 0) hq)

/-- Restricting `Problem.idBaire` to `noncomputableStreams` lies strictly below `Problem.idBaire`:
$\mathrm{id}|_{\mathrm{noncomputableStreams}} <_{\mathrm{W}} \mathrm{id}$. -/
theorem weihrauchStrictLt_restrictDom_noncomputableStreams_idBaire :
    WeihrauchStrictLt (restrictDom Problem.idBaire noncomputableStreams) Problem.idBaire :=
  weihrauchStrictLt_idBaire_iff_exists_restrictDom.mpr
    ⟨noncomputableStreams, Set.Subset.rfl, WeihrauchEquiv.refl _⟩

/-- `emptyProblem` lies strictly below `restrictDom Problem.idBaire noncomputableStreams`:
$\emptyset <_{\mathrm{W}} \mathrm{id}|_{\mathrm{noncomputableStreams}}$. -/
theorem weihrauchStrictLt_emptyProblem_restrictDom_noncomputableStreams :
    WeihrauchStrictLt emptyProblem (restrictDom Problem.idBaire noncomputableStreams) := by
  refine ⟨weihrauchReducible_emptyProblem _, fun hred ↦ ?_⟩
  have hempty : (restrictDom Problem.idBaire noncomputableStreams).dom = ∅ :=
    weihrauchReducible_emptyProblem_iff.mp hred
  obtain ⟨q, hq⟩ := noncomputableStreams_nonempty
  have hmem : q ∈ (restrictDom Problem.idBaire noncomputableStreams).dom :=
    ⟨q, mem_restrictDom_toMultifunction_iff.mpr ⟨hq, by simp⟩⟩
  rw [hempty] at hmem
  exact hmem

/-- There exists a Baire-space problem strictly between `emptyProblem` and `Problem.idBaire`. -/
theorem exists_weihrauchStrictLt_between_emptyProblem_idBaire :
    ∃ h : Problem (ℕ → ℕ) (ℕ → ℕ),
      h.ρX = Representation.idBaire ∧ h.ρY = Representation.idBaire ∧
      WeihrauchStrictLt emptyProblem h ∧ WeihrauchStrictLt h Problem.idBaire :=
  ⟨restrictDom Problem.idBaire noncomputableStreams, by simp, by simp,
    weihrauchStrictLt_emptyProblem_restrictDom_noncomputableStreams,
    weihrauchStrictLt_restrictDom_noncomputableStreams_idBaire⟩

/-- Minimal-cover property of `Problem.idBaire` above
`restrictDom Problem.idBaire noncomputableStreams`: every problem `h` with
$\mathrm{id}|_{\mathrm{noncomputableStreams}} \le_{\mathrm{W}} h \le_{\mathrm{W}} \mathrm{id}$ is
Weihrauch equivalent to one of the two endpoints. -/
theorem eq_or_eq_of_restrictDom_noncomputableStreams_le_le_idBaire {X Y : Type*}
    {h : Problem X Y}
    (h₁ : WeihrauchReducible (restrictDom Problem.idBaire noncomputableStreams) h)
    (h₂ : WeihrauchReducible h Problem.idBaire) :
    WeihrauchEquiv h (restrictDom Problem.idBaire noncomputableStreams) ∨
      WeihrauchEquiv h Problem.idBaire := by
  classical
  by_cases hc : ∃ p ∈ h.realizerDom, Computable p
  · obtain ⟨p, hp, hcp⟩ := hc
    exact Or.inr ⟨h₂, weihrauchReducible_idBaire_of_mem_realizerDom hp hcp⟩
  · have hsub : h.realizerDom ⊆ noncomputableStreams := fun p hp hcp ↦ hc ⟨p, hp, hcp⟩
    have heqv := weihrauchReducible_idBaire_iff_weihrauchEquiv_restrictDom.mp h₂
    exact Or.inl ⟨heqv.1.trans (weihrauchReducible_restrictDom_mono Problem.idBaire hsub), h₁⟩

/-- In `WeihrauchDegree`, `Problem.idBaire.degree` covers
`(restrictDom Problem.idBaire noncomputableStreams).degree` with no strictly intermediate
Weihrauch degree. -/
theorem covBy_restrictDom_noncomputableStreams_idBaire_degree :
    CovBy (restrictDom Problem.idBaire noncomputableStreams).degree Problem.idBaire.degree := by
  refine ⟨Problem.degree_lt_degree_iff.mpr
      weihrauchStrictLt_restrictDom_noncomputableStreams_idBaire,
    fun d hd₁ hd₂ ↦ ?_⟩
  obtain ⟨h, rfl⟩ : ∃ h : Problem (ℕ → ℕ) (ℕ → ℕ), h.degree = d :=
    Quotient.inductionOn' d fun h ↦
      ⟨h, Quotient.sound (s := baireWeihrauchSetoid) (weihrauchEquiv_toBaire h).symm⟩
  have hle₁ := Problem.degree_le_degree_iff.mp hd₁.le
  have hle₂ := Problem.degree_le_degree_iff.mp hd₂.le
  rcases eq_or_eq_of_restrictDom_noncomputableStreams_le_le_idBaire hle₁ hle₂ with heqv | heqv
  · exact hd₁.ne' (Problem.degree_eq_degree_iff.mpr heqv)
  · exact hd₂.ne (Problem.degree_eq_degree_iff.mpr heqv)

end LowerConeOfIdBaire

end Papers.arxiv_2402_13163
