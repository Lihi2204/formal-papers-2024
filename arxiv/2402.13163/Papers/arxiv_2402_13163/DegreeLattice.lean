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

public import Papers.arxiv_2402_13163.Basic

/-!
# Distributive Lattice of Weihrauch Degrees, Cylinders, Join-Irreducibility, and Fractals

This module develops the Weihrauch lattice meet, the distributive lattice structure on
`Computability.WeihrauchDegree`, sequential problem composition, cylinders, join-irreducible
problems and degrees, and Baire-space fractals under standard Lean axioms for Andrews, Lempp,
Marcone, Miller, and Valenti, *A jump operator on the Weihrauch degrees* (`arXiv:2402.13163v2`):

- Weihrauch meet `meet`, its greatest-lower-bound property, left distributivity of
  `Problem.coprod` over `meet`, and `SemilatticeInf` / `Lattice` / `DistribLattice` on
  `WeihrauchDegree`.
- Sequential problem composition `compProblem` and strict strong Weihrauch reducibility
  `StrongWeihrauchStrictLt`.
- Cylinders `IsCylinder`, $\mathrm{id}_{\mathbb{N}^\mathbb{N}} \times f \le_{\mathrm{sW}} f$, and
  `isCylinder_idBaire`.
- Join-irreducible problems `IsJoinIrreducibleProblem` and degrees `IsJoinIrreducibleDegree`,
  Baire-space fractals `IsBaireFractal`, and `IsBaireFractal.isJoinIrreducibleProblem`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`): Section 2
  (`\label{sec:background}`, lines 227–239, 656), Section 3
  (`\label{thm:total_and_join_irreducible}`, lines 950–966), and Section 4
  (`\label{thm:TCN_fractal}`, lines 1648–1652, 1713).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section MeetAndComp

/-- Weihrauch lattice meet $f \sqcap g$ on pairs of inputs: requires both components to lie in the
respective domains and accepts either a tagged solution for $f$ or a tagged solution for $g$. -/
def meet {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) : Problem (X × U) (Y ⊕ V) :=
  ⟨f.ρX.prod g.ρX, f.ρY.sum g.ρY, ⟨fun xz ↦ {s : Y ⊕ V | xz.1 ∈ f.dom ∧ xz.2 ∈ g.dom ∧
    ((∃ y ∈ f.toMultifunction xz.1, s = Sum.inl y) ∨
     (∃ v ∈ g.toMultifunction xz.2, s = Sum.inr v))}⟩⟩
/-- Definitional equality for `meet`. -/
theorem meet_def {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    meet f g = ⟨f.ρX.prod g.ρX, f.ρY.sum g.ρY, ⟨fun xz ↦ {s : Y ⊕ V |
      xz.1 ∈ f.dom ∧ xz.2 ∈ g.dom ∧ ((∃ y ∈ f.toMultifunction xz.1, s = Sum.inl y) ∨
        (∃ v ∈ g.toMultifunction xz.2, s = Sum.inr v))}⟩⟩ := by rfl
/-- Input representation of `meet f g`. -/
@[simp, grind =] theorem meet_ρX {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    (meet f g).ρX = f.ρX.prod g.ρX := by rfl
/-- Output representation of `meet f g`. -/
@[simp, grind =] theorem meet_ρY {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    (meet f g).ρY = f.ρY.sum g.ρY := by rfl
/-- Membership characterization for `(meet f g).toMultifunction xz`. -/
@[simp, grind =] theorem mem_meet_toMultifunction_iff {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} {xz : X × U} {s : Y ⊕ V} :
    s ∈ (meet f g).toMultifunction xz ↔ xz.1 ∈ f.dom ∧ xz.2 ∈ g.dom ∧
      ((∃ y ∈ f.toMultifunction xz.1, s = Sum.inl y) ∨
       (∃ v ∈ g.toMultifunction xz.2, s = Sum.inr v)) := by rfl
/-- Multi-function domain of `meet f g` equals `f.dom ×ˢ g.dom`. -/
@[simp, grind =] theorem meet_toMultifunction_dom {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) : (meet f g).toMultifunction.dom = f.dom ×ˢ g.dom := by
  ext ⟨x, z⟩
  simp only [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def,
    mem_meet_toMultifunction_iff, Set.mem_prod]
  exact ⟨fun ⟨_, hx, hz, _⟩ ↦ ⟨hx, hz⟩,
    fun ⟨⟨y, hy⟩, hz⟩ ↦ ⟨Sum.inl y, ⟨y, hy⟩, hz, Or.inl ⟨y, hy, rfl⟩⟩⟩
/-- Domain of `meet f g` equals `f.dom ×ˢ g.dom`. -/
@[grind =] theorem meet_dom {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    (meet f g).dom = f.dom ×ˢ g.dom := meet_toMultifunction_dom f g

/-- Left projection of `meet`: $f \sqcap g \le_{\mathrm{sW}} f$. -/
theorem strongWeihrauchReducible_meet_left {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) : StrongWeihrauchReducible (meet f g) f := by
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ Part.some (fstStream p), fun r ↦ Part.some (prependTag 0 r),
      isType2Computable_fstStream, isType2Computable_prependTag 0,
      fun p xz hxzp ⟨_, hxf, hzg, _⟩ ↦ ?_⟩
  obtain ⟨hx, _⟩ := Representation.mem_prod_iff.mp hxzp
  rw [← fstStream_eq_evenSubseq] at hx
  exact ⟨fstStream p, Part.mem_some _, xz.1, hx, hxf, fun r y hyr hyf ↦
    ⟨prependTag 0 r, Part.mem_some _, Sum.inl y, by simp [hyr], ⟨hxf, hzg, Or.inl ⟨y, hyf, rfl⟩⟩⟩⟩
/-- Right projection of `meet`: $f \sqcap g \le_{\mathrm{sW}} g$. -/
theorem strongWeihrauchReducible_meet_right {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) : StrongWeihrauchReducible (meet f g) g := by
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ Part.some (sndStream p), fun r ↦ Part.some (prependTag 1 r),
      isType2Computable_sndStream, isType2Computable_prependTag 1,
      fun p xz hxzp ⟨_, hxf, hzg, _⟩ ↦ ?_⟩
  obtain ⟨_, hz⟩ := Representation.mem_prod_iff.mp hxzp
  rw [← sndStream_eq_oddSubseq] at hz
  exact ⟨sndStream p, Part.mem_some _, xz.2, hz, hzg, fun r v hvr hvg ↦
    ⟨prependTag 1 r, Part.mem_some _, Sum.inr v, by simp [hvr], ⟨hxf, hzg, Or.inr ⟨v, hvg, rfl⟩⟩⟩⟩
/-- Left projection of `meet`: $f \sqcap g \le_{\mathrm{W}} f$. -/
theorem weihrauchReducible_meet_left {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) : WeihrauchReducible (meet f g) f :=
  (strongWeihrauchReducible_meet_left f g).weihrauchReducible
/-- Right projection of `meet`: $f \sqcap g \le_{\mathrm{W}} g$. -/
theorem weihrauchReducible_meet_right {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) : WeihrauchReducible (meet f g) g :=
  (strongWeihrauchReducible_meet_right f g).weihrauchReducible

private lemma isType2Computable_some_comp {f g : (ℕ → ℕ) → (ℕ → ℕ)}
    (hg : IsType2Computable (fun p ↦ Part.some (g p)))
    (hf : IsType2Computable (fun p ↦ Part.some (f p))) :
    IsType2Computable (fun p ↦ Part.some (g (f p))) := by
  simpa only [Part.bind_some] using hg.comp hf

private lemma isType2Computable_comp_some (F : (ℕ → ℕ) →. (ℕ → ℕ)) {g : (ℕ → ℕ) → (ℕ → ℕ)}
    (hF : IsType2Computable F) (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ F (g p)) := by
  have h := hF.comp hg
  rwa [show (fun p ↦ (Part.some (g p)).bind fun x ↦ F x) = fun p ↦ F (g p) from
    funext fun _ ↦ by simp] at h

private lemma isType2Computable_some_pair {f g : (ℕ → ℕ) → (ℕ → ℕ)}
    (hf : IsType2Computable (fun p ↦ Part.some (f p)))
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ Part.some (pairStream (f p) (g p))) := by
  have h := hf.pair hg
  rwa [show (fun p ↦ (Part.some (f p)).bind fun x ↦ (Part.some (g p)).map (pairStream x)) =
    fun p ↦ Part.some (pairStream (f p) (g p)) from funext fun _ ↦ by simp] at h

private lemma isType2Computable_ite_eq (c val : ℕ) {F₀ F₁ : (ℕ → ℕ) →. (ℕ → ℕ)}
    (h₀ : IsType2Computable F₀) (h₁ : IsType2Computable F₁) :
    IsType2Computable (fun p ↦ if p c = val then F₀ p else F₁ p) := by
  obtain ⟨φ₀, hc₀, hφ₀, rfl⟩ := isType2Computable_iff.mp h₀
  obtain ⟨φ₁, hc₁, hφ₁, rfl⟩ := isType2Computable_iff.mp h₁
  let step : List ℕ → ℕ → Option ℕ := fun w k ↦
    bif decide (c < w.length) then
      bif decide (w[c]? = some val) then (φ₀ w)[k]? else (φ₁ w)[k]?
    else none
  have hlen : Primrec fun w : List ℕ ↦ decide (c < w.length) :=
    (Primrec.nat_lt.comp (Primrec.const c) Primrec.list_length).decide
  have heq : Primrec fun w : List ℕ ↦ decide (w[c]? = some val) :=
    (Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const c))
      (Primrec.const (some val))).decide
  have hcomp : Computable₂ step :=
    (Computable.cond (hlen.to_comp.comp Computable.fst)
      (Computable.cond (heq.to_comp.comp Computable.fst)
        (Computable.list_getElem?.comp (hc₀.comp Computable.fst) Computable.snd)
        (Computable.list_getElem?.comp (hc₁.comp Computable.fst) Computable.snd))
      (Computable.const none)).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv k b hb ↦ by
    dsimp only [step] at hb ⊢
    cases hcu : decide (c < u.length) <;> simp only [hcu, Bool.cond_false, Bool.cond_true] at hb
    · cases hb
    · have hcu' : c < u.length := of_decide_eq_true hcu
      have hget : v[c]? = u[c]? := by
        rcases huv with ⟨t, rfl⟩; exact List.getElem?_append_left hcu'
      simp only [decide_eq_true (hcu'.trans_le huv.length_le), hget, Bool.cond_true]
      cases hv : decide (u[c]? = some val) <;>
        simp only [hv, Bool.cond_true, Bool.cond_false] at hb ⊢
      · exact hφ₁.getElem?_eq_some huv hb
      · exact hφ₀.getElem?_eq_some huv hb
  refine IsType2Computable.of_step hcomp hcons fun p q ↦ ?_
  have hbranch : ∀ (φ : List ℕ → List ℕ), IsPrefixMonotone φ →
      (∀ ⦃n : ℕ⦄, c < n → step (prefixWord p n) = fun k ↦ (φ (prefixWord p n))[k]?) →
      (q ∈ evalWordMachine φ p ↔ ∀ k : ℕ, ∃ n : ℕ, step (prefixWord p n) k = some (q k)) := by
    intro φ hφ hstep_gt; rw [hφ.mem_evalWordMachine_iff_exists_getElem?]
    refine ⟨fun hall k ↦ ?_, fun hall k ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hall k
      have hm' := hφ.getElem?_eq_some
        (prefixWord_isPrefix_iff.mpr (Nat.le_max_right (c + 1) m)) hm
      exact ⟨max (c + 1) m, by rwa [hstep_gt (Nat.lt_of_succ_le (Nat.le_max_left (c + 1) m))]⟩
    · obtain ⟨n, hn⟩ := hall k
      by_cases hcn : c < n
      · exact ⟨n, by rwa [hstep_gt hcn] at hn⟩
      · simp [step, hcn] at hn
  split_ifs with hpc
  · exact hbranch φ₀ hφ₀ fun n hcn ↦ funext fun k ↦ by simp [step, hcn, hpc]
  · exact hbranch φ₁ hφ₁ fun n hcn ↦ funext fun k ↦ by simp [step, hcn, hpc]
/-- Universal greatest-lower-bound property of `meet`: $h \le_{\mathrm{W}} f \sqcap g$ iff
$h \le_{\mathrm{W}} f$ and $h \le_{\mathrm{W}} g$. -/
theorem weihrauchReducible_meet_iff {A B X Y U V : Type*}
    {h : Problem A B} {f : Problem X Y} {g : Problem U V} :
    WeihrauchReducible h (meet f g) ↔ WeihrauchReducible h f ∧ WeihrauchReducible h g := by
  refine ⟨fun hfg ↦ ⟨hfg.trans (weihrauchReducible_meet_left f g),
      hfg.trans (weihrauchReducible_meet_right f g)⟩, fun ⟨hf, hg⟩ ↦ ?_⟩
  obtain ⟨Hf, Kf, hcHf, hcKf, hptf⟩ := weihrauchReducible_iff_pointwise.mp hf
  obtain ⟨Hg, Kg, hcHg, hcKg, hptg⟩ := weihrauchReducible_iff_pointwise.mp hg
  have hcUntag := isType2Computable_some_pair isType2Computable_fstStream
    (isType2Computable_some_comp isType2Computable_tailStream isType2Computable_sndStream)
  let K : (ℕ → ℕ) →. (ℕ → ℕ) := fun pr ↦
    if pr 1 = 0 then Kf (pairStream (fstStream pr) (tailStream (sndStream pr)))
    else Kg (pairStream (fstStream pr) (tailStream (sndStream pr)))
  refine weihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ (Hf p).bind fun u ↦ (Hg p).map fun v ↦ pairStream u v, K, hcHf.pair hcHg,
      isType2Computable_ite_eq 1 0 (isType2Computable_comp_some Kf hcKf hcUntag)
        (isType2Computable_comp_some Kg hcKg hcUntag), fun p a hap hne ↦ ?_⟩
  obtain ⟨pf, hpf, xf, hxf, hnef, hKf⟩ := hptf hap hne
  obtain ⟨pg, hpg, xg, hxg, hneg, hKg⟩ := hptg hap hne
  refine ⟨pairStream pf pg,
    Part.mem_bind_iff.mpr ⟨pf, hpf, (Part.mem_map_iff _).mpr ⟨pg, hpg, rfl⟩⟩,
    (xf, xg), by simp [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq, hxf, hxg],
    let ⟨yf, hyf⟩ := hnef; ⟨Sum.inl yf, ⟨yf, hyf⟩, hneg, Or.inl ⟨yf, hyf, rfl⟩⟩,
    fun r s hsr hsrel ↦ ?_⟩
  rcases hsrel with ⟨_, _, ⟨y, hyf, rfl⟩ | ⟨v, hvg, rfl⟩⟩
  · have hsr' : r 0 = 0 ∧ y ∈ f.ρY (tailStream r) := by simpa [← tailStream_eq_tailSeq] using hsr
    obtain ⟨q, hq, b, hbq, hba⟩ := hKf hsr'.2 hyf
    have hr0 : pairStream p r 1 = 0 := (pairStream_two_mul_add_one p r 0).trans hsr'.1
    exact ⟨q, by simp [K, hr0, hq], b, hbq, hba⟩
  · have hsr' : r 0 = 1 ∧ v ∈ g.ρY (tailStream r) := by simpa [← tailStream_eq_tailSeq] using hsr
    obtain ⟨q, hq, b, hbq, hba⟩ := hKg hsr'.2 hvg
    have hr1 : pairStream p r 1 = 1 := (pairStream_two_mul_add_one p r 0).trans hsr'.1
    exact ⟨q, by simp [K, hr1, hq], b, hbq, hba⟩
/-- `meet` is monotone under computable Weihrauch reducibility. -/
theorem weihrauchReducible_meet_congr {X₁ Y₁ U₁ V₁ X₂ Y₂ U₂ V₂ : Type*}
    {f₁ : Problem X₁ Y₁} {g₁ : Problem U₁ V₁} {f₂ : Problem X₂ Y₂} {g₂ : Problem U₂ V₂}
    (hf : WeihrauchReducible f₁ f₂) (hg : WeihrauchReducible g₁ g₂) :
    WeihrauchReducible (meet f₁ g₁) (meet f₂ g₂) :=
  weihrauchReducible_meet_iff.mpr
    ⟨(weihrauchReducible_meet_left f₁ g₁).trans hf,
      (weihrauchReducible_meet_right f₁ g₁).trans hg⟩
/-- `meet` preserves computable Weihrauch equivalence. -/
theorem weihrauchEquiv_meet_congr {X₁ Y₁ U₁ V₁ X₂ Y₂ U₂ V₂ : Type*}
    {f₁ : Problem X₁ Y₁} {g₁ : Problem U₁ V₁} {f₂ : Problem X₂ Y₂} {g₂ : Problem U₂ V₂}
    (hf : WeihrauchEquiv f₁ f₂) (hg : WeihrauchEquiv g₁ g₂) :
    WeihrauchEquiv (meet f₁ g₁) (meet f₂ g₂) :=
  ⟨weihrauchReducible_meet_congr hf.1 hg.1, weihrauchReducible_meet_congr hf.2 hg.2⟩
/-- Greatest lower bound on `WeihrauchDegree` induced by `meet`. -/
scoped instance instSemilatticeInfWeihrauchDegree : SemilatticeInf WeihrauchDegree where
  inf := Quotient.map₂ (sa := baireWeihrauchSetoid) (sb := baireWeihrauchSetoid)
    (sc := baireWeihrauchSetoid) (fun f g : Problem (ℕ → ℕ) (ℕ → ℕ) ↦ (meet f g).toBaire)
    (fun _ _ hf _ _ hg ↦
      ⟨weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr
          (weihrauchReducible_meet_congr hf.1 hg.1)),
        weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr
          (weihrauchReducible_meet_congr hf.2 hg.2))⟩)
  inf_le_left a b := Quotient.inductionOn₂' a b fun f g ↦
    weihrauchReducible_toBaire_left.mpr (weihrauchReducible_meet_left f g)
  inf_le_right a b := Quotient.inductionOn₂' a b fun f g ↦
    weihrauchReducible_toBaire_left.mpr (weihrauchReducible_meet_right f g)
  le_inf a b c := Quotient.inductionOn₃' a b c fun _ _ _ hhf hhg ↦
    weihrauchReducible_toBaire_right.mpr (weihrauchReducible_meet_iff.mpr ⟨hhf, hhg⟩)
/-- The Weihrauch degree of `meet f g` is `f.degree ⊓ g.degree`. -/
@[simp, grind =] theorem degree_meet {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    (meet f g).degree = f.degree ⊓ g.degree :=
  Quotient.sound (s := baireWeihrauchSetoid)
    ⟨weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr
        (weihrauchEquiv_meet_congr (weihrauchEquiv_toBaire f) (weihrauchEquiv_toBaire g)).1),
      weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr
        (weihrauchEquiv_meet_congr (weihrauchEquiv_toBaire f) (weihrauchEquiv_toBaire g)).2)⟩
private lemma pairStream_tailStream_fstStream_sndStream (p : ℕ → ℕ) :
    pairStream (tailStream (fstStream p)) (tailStream (sndStream p)) =
      tailStream (tailStream p) := by
  ext k; have hk := Nat.bodd_add_div2 k
  cases hb : k.bodd <;>
    simp only [pairStream_apply, tailStream_apply, fstStream_apply, sndStream_apply, hb,
      Bool.cond_true, Bool.cond_false, Bool.toNat_true, Bool.toNat_false] at hk ⊢ <;>
    exact congrArg p (by omega)
private lemma weihrauchReducible_meet_coprod_baire (F G M : Multifunction (ℕ → ℕ) (ℕ → ℕ)) :
    let f : Problem (ℕ → ℕ) (ℕ → ℕ) := ⟨Representation.idBaire, Representation.idBaire, F⟩
    let g : Problem (ℕ → ℕ) (ℕ → ℕ) := ⟨Representation.idBaire, Representation.idBaire, G⟩
    let h : Problem (ℕ → ℕ) (ℕ → ℕ) := ⟨Representation.idBaire, Representation.idBaire, M⟩
    WeihrauchReducible (meet (f.coprod g) (f.coprod h)) (f.coprod (meet g h)) := by
  intro f g h
  let sc := @isType2Computable_some_comp
  let H : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦
    if p 0 = 0 then Part.some (prependTag 0 (tailStream (fstStream p)))
    else if p 1 = 0 then Part.some (prependTag 0 (tailStream (sndStream p)))
    else Part.some (prependTag 1 (tailStream (tailStream p)))
  let K : (ℕ → ℕ) →. (ℕ → ℕ) := fun pr ↦
    if pr 0 = 0 then Part.some (prependTag 0 (sndStream pr))
    else if pr 2 = 0 then Part.some (prependTag 1 (sndStream pr))
    else if pr 3 = 0 then
      Part.some (prependTag 0 (prependTag 1 (tailStream (tailStream (sndStream pr)))))
    else Part.some (prependTag 1 (prependTag 1 (tailStream (tailStream (sndStream pr)))))
  have hcT : IsType2Computable (fun s ↦ Part.some (tailStream s)) := isType2Computable_tailStream
  have hcH : IsType2Computable H :=
    isType2Computable_ite_eq 0 0
      (sc (isType2Computable_prependTag 0) (sc hcT isType2Computable_fstStream))
      (isType2Computable_ite_eq 1 0
        (sc (isType2Computable_prependTag 0) (sc hcT isType2Computable_sndStream))
        (sc (isType2Computable_prependTag 1) (sc hcT hcT)))
  have hcT₂ : IsType2Computable (fun pr ↦ Part.some (tailStream (tailStream (sndStream pr)))) :=
    sc hcT (sc hcT isType2Computable_sndStream)
  have hcK : IsType2Computable K :=
    isType2Computable_ite_eq 0 0 (sc (isType2Computable_prependTag 0) isType2Computable_sndStream)
      (isType2Computable_ite_eq 2 0
        (sc (isType2Computable_prependTag 1) isType2Computable_sndStream)
        (isType2Computable_ite_eq 3 0
          (sc (isType2Computable_prependTag 0) (sc (isType2Computable_prependTag 1) hcT₂))
          (sc (isType2Computable_prependTag 1) (sc (isType2Computable_prependTag 1) hcT₂))))
  refine weihrauchReducible_iff_pointwise.mpr
    ⟨H, K, hcH, hcK, fun p s₁₂ hs₁₂p ⟨_, hs₁, hs₂, _⟩ ↦ ?_⟩
  obtain ⟨hs₁u, hs₂v⟩ := Representation.mem_prod_iff.mp hs₁₂p
  rw [← fstStream_eq_evenSubseq] at hs₁u; rw [← sndStream_eq_oddSubseq] at hs₂v
  rcases (by simpa [f, g, ← tailStream_eq_tailSeq] using hs₁u :
      (fstStream p 0 = 0 ∧ s₁₂.1 = Sum.inl (tailStream (fstStream p))) ∨
      (fstStream p 0 = 1 ∧ s₁₂.1 = Sum.inr (tailStream (fstStream p)))) with
    ⟨hp0, hseq₁⟩ | ⟨hp0, hseq₁⟩
  · rw [fstStream_apply] at hp0
    have hdom₁ : tailStream (fstStream p) ∈ F.dom := (Multifunction.mem_coprod_dom_inl_iff F G).mp
      (by rwa [hseq₁, Problem.dom_eq, Problem.coprod_toMultifunction] at hs₁)
    refine ⟨prependTag 0 (tailStream (fstStream p)), by simp [H, hp0],
      Sum.inl (tailStream (fstStream p)), by simp [f],
      by simpa [f, Multifunction.mem_dom_iff] using hdom₁, fun r out houtr houtrel ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := houtrel
    have hr : r 0 = 0 ∧ y = tailSeq r := by simpa [f] using houtr
    have hp0' : pairStream p r 0 = 0 := (pairStream_two_mul p r 0).trans hp0
    exact ⟨prependTag 0 r, by simp [K, hp0'], Sum.inl (Sum.inl y), by simp [f, hr.1, hr.2],
      ⟨hs₁, hs₂, Or.inl ⟨Sum.inl y, by simp [f, g, hseq₁, hy], rfl⟩⟩⟩
  · rw [fstStream_apply] at hp0
    rcases (by simpa [f, h, ← tailStream_eq_tailSeq] using hs₂v :
        (sndStream p 0 = 0 ∧ s₁₂.2 = Sum.inl (tailStream (sndStream p))) ∨
        (sndStream p 0 = 1 ∧ s₁₂.2 = Sum.inr (tailStream (sndStream p)))) with
      ⟨hp1, hseq₂⟩ | ⟨hp1, hseq₂⟩
    · rw [sndStream_apply] at hp1
      have hdom₂ : tailStream (sndStream p) ∈ F.dom :=
        (Multifunction.mem_coprod_dom_inl_iff F M).mp
          (by rwa [hseq₂, Problem.dom_eq, Problem.coprod_toMultifunction] at hs₂)
      refine ⟨prependTag 0 (tailStream (sndStream p)), by simp [H, hp0, hp1],
        Sum.inl (tailStream (sndStream p)), by simp [f],
        by simpa [f, Multifunction.mem_dom_iff] using hdom₂, fun r out houtr houtrel ↦ ?_⟩
      obtain ⟨y, hy, rfl⟩ := houtrel
      have hr : r 0 = 0 ∧ y = tailSeq r := by simpa [f] using houtr
      have hp0' : pairStream p r 0 = 1 := (pairStream_two_mul p r 0).trans hp0
      have hp1' : pairStream p r 2 = 0 := (pairStream_two_mul p r 1).trans hp1
      exact ⟨prependTag 1 r, by simp [K, hp0', hp1'], Sum.inr (Sum.inl y),
        by simp [f, hr.1, hr.2], ⟨hs₁, hs₂, Or.inr ⟨Sum.inl y, by simp [f, h, hseq₂, hy], rfl⟩⟩⟩
    · rw [sndStream_apply] at hp1
      have hdom₁ : tailStream (fstStream p) ∈ G.dom :=
        (Multifunction.mem_coprod_dom_inr_iff F G).mp
          (by rwa [hseq₁, Problem.dom_eq, Problem.coprod_toMultifunction] at hs₁)
      have hdom₂ : tailStream (sndStream p) ∈ M.dom :=
        (Multifunction.mem_coprod_dom_inr_iff F M).mp
          (by rwa [hseq₂, Problem.dom_eq, Problem.coprod_toMultifunction] at hs₂)
      have hpair : (tailStream (fstStream p), tailStream (sndStream p)) ∈
          (g.ρX.prod h.ρX) (tailStream (tailStream p)) := by
        rw [← pairStream_tailStream_fstStream_sndStream]
        simp [g, h, ← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq]
      have hne_gh : ((meet g h).toMultifunction
          (tailStream (fstStream p), tailStream (sndStream p))).Nonempty :=
        let ⟨v₀, hv₀⟩ := hdom₁; ⟨Sum.inl v₀, ⟨v₀, hv₀⟩, hdom₂, Or.inl ⟨v₀, hv₀, rfl⟩⟩
      refine ⟨prependTag 1 (tailStream (tailStream p)), by simp [H, hp0, hp1],
        Sum.inr (tailStream (fstStream p), tailStream (sndStream p)),
        Representation.mem_sum_iff.mpr (Or.inr ⟨by simp, _, by rwa [tailSeq_prependTag], rfl⟩),
        hne_gh.image Sum.inr, fun r out houtr houtrel ↦ ?_⟩
      obtain ⟨vz, hvz_rel, rfl⟩ := houtrel
      rcases Representation.mem_sum_iff.mp houtr with ⟨_, _, _, ⟨⟩⟩ | ⟨_, vz', hvz, hvzeq⟩
      cases Sum.inr.inj hvzeq
      have hp0' : pairStream p r 0 = 1 := (pairStream_two_mul p r 0).trans hp0
      have hp1' : pairStream p r 2 = 1 := (pairStream_two_mul p r 1).trans hp1
      rcases hvz_rel with ⟨_, _, ⟨v, hv, rfl⟩ | ⟨z, hz, rfl⟩⟩
      · have htr : tailSeq r 0 = 0 ∧ v = tailSeq (tailSeq r) := by simpa [g, h] using hvz
        have hr1 : pairStream p r 3 = 0 := (pairStream_two_mul_add_one p r 1).trans htr.1
        exact ⟨prependTag 0 (prependTag 1 (tailStream (tailStream r))),
          by simp [K, hp0', hp1', hr1], Sum.inl (Sum.inr v),
          by simp [f, g, tailStream_eq_tailSeq, htr.2],
          ⟨hs₁, hs₂, Or.inl ⟨Sum.inr v, by simp [f, g, hseq₁, hv], rfl⟩⟩⟩
      · have htr : tailSeq r 0 = 1 ∧ z = tailSeq (tailSeq r) := by simpa [g, h] using hvz
        have hr1 : pairStream p r 3 = 1 := (pairStream_two_mul_add_one p r 1).trans htr.1
        exact ⟨prependTag 1 (prependTag 1 (tailStream (tailStream r))),
          by simp [K, hp0', hp1', hr1], Sum.inr (Sum.inr z),
          by simp [f, h, tailStream_eq_tailSeq, htr.2],
          ⟨hs₁, hs₂, Or.inr ⟨Sum.inr z, by simp [f, h, hseq₂, hz], rfl⟩⟩⟩

private lemma exists_baire_degree_eq (d : WeihrauchDegree) :
    ∃ g : Problem (ℕ → ℕ) (ℕ → ℕ), g.degree = d :=
  Quotient.inductionOn' d fun g ↦
    ⟨g, Quotient.sound (s := baireWeihrauchSetoid) (weihrauchEquiv_toBaire g).symm⟩

/-- Lattice structure on `WeihrauchDegree` combining `Problem.coprod` (`⊔`) and `meet` (`⊓`). -/
scoped instance instLatticeWeihrauchDegree : Lattice WeihrauchDegree where
  __ := instSemilatticeSupWeihrauchDegree
  __ := instSemilatticeInfWeihrauchDegree
/-- Distributive lattice structure on `WeihrauchDegree`. -/
scoped instance instDistribLatticeWeihrauchDegree : DistribLattice WeihrauchDegree where
  __ := instLatticeWeihrauchDegree
  le_sup_inf x y z := by
    obtain ⟨f, rfl⟩ := exists_baire_degree_eq x
    obtain ⟨g, rfl⟩ := exists_baire_degree_eq y
    obtain ⟨h, rfl⟩ := exists_baire_degree_eq z
    have htb : ∀ P : Problem (ℕ → ℕ) (ℕ → ℕ), P.degree = P.toBaire.degree :=
      fun P ↦ Problem.degree_eq_degree_iff.mpr (weihrauchEquiv_toBaire P)
    rw [htb f, htb g, htb h, ← Problem.degree_coprod, ← Problem.degree_coprod, ← degree_meet,
      ← degree_meet, ← Problem.degree_coprod, Problem.degree_le_degree_iff]
    exact weihrauchReducible_meet_coprod_baire
      f.toBaire.toMultifunction g.toBaire.toMultifunction h.toBaire.toMultifunction
/-- Problem-level left distributivity of `Problem.coprod` over `meet`:
$(f \sqcup g) \sqcap (f \sqcup h) \le_{\mathrm{W}} f \sqcup (g \sqcap h)$. -/
theorem weihrauchReducible_meet_coprod_left {X Y U V W Z : Type*}
    (f : Problem X Y) (g : Problem U V) (h : Problem W Z) :
    WeihrauchReducible (meet (f.coprod g) (f.coprod h)) (f.coprod (meet g h)) := by
  rw [← Problem.degree_le_degree_iff, degree_meet, Problem.degree_coprod,
    Problem.degree_coprod, Problem.degree_coprod, degree_meet]
  exact le_sup_inf

/-- Sequential problem composition $f \circ g$ on represented spaces. -/
def compProblem {X Y Z : Type*} (f : Problem Y Z) (g : Problem X Y) : Problem X Z :=
  ⟨g.ρX, f.ρY, ⟨fun x ↦ {z : Z | x ∈ g.dom ∧ (∀ y ∈ g.toMultifunction x, y ∈ f.dom) ∧
    ∃ y ∈ g.toMultifunction x, z ∈ f.toMultifunction y}⟩⟩
/-- Definitional equality for `compProblem`. -/
theorem compProblem_def {X Y Z : Type*} (f : Problem Y Z) (g : Problem X Y) :
    compProblem f g = ⟨g.ρX, f.ρY, ⟨fun x ↦ {z : Z | x ∈ g.dom ∧
      (∀ y ∈ g.toMultifunction x, y ∈ f.dom) ∧
        ∃ y ∈ g.toMultifunction x, z ∈ f.toMultifunction y}⟩⟩ := by rfl
/-- Input representation of `compProblem f g`. -/
@[simp, grind =] theorem compProblem_ρX {X Y Z : Type*}
    (f : Problem Y Z) (g : Problem X Y) : (compProblem f g).ρX = g.ρX := by rfl
/-- Output representation of `compProblem f g`. -/
@[simp, grind =] theorem compProblem_ρY {X Y Z : Type*}
    (f : Problem Y Z) (g : Problem X Y) : (compProblem f g).ρY = f.ρY := by rfl
/-- Membership characterization for `(compProblem f g).toMultifunction x`. -/
@[simp, grind =] theorem mem_compProblem_toMultifunction_iff {X Y Z : Type*}
    {f : Problem Y Z} {g : Problem X Y} {x : X} {z : Z} :
    z ∈ (compProblem f g).toMultifunction x ↔ x ∈ g.dom ∧
      (∀ y ∈ g.toMultifunction x, y ∈ f.dom) ∧
        ∃ y ∈ g.toMultifunction x, z ∈ f.toMultifunction y := by rfl
/-- Multi-function domain of `compProblem f g`. -/
@[simp, grind =] theorem compProblem_toMultifunction_dom {X Y Z : Type*}
    (f : Problem Y Z) (g : Problem X Y) : (compProblem f g).toMultifunction.dom =
      {x : X | x ∈ g.dom ∧ ∀ y ∈ g.toMultifunction x, y ∈ f.dom} := by
  ext x
  simp only [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def,
    mem_compProblem_toMultifunction_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hxg, hsub, _⟩ ↦ ⟨hxg, hsub⟩,
    fun ⟨⟨y, hy⟩, hsub⟩ ↦ let ⟨z, hz⟩ := hsub y hy; ⟨z, ⟨y, hy⟩, hsub, y, hy, hz⟩⟩
/-- Domain of `compProblem f g`. -/
@[grind =] theorem compProblem_dom {X Y Z : Type*} (f : Problem Y Z) (g : Problem X Y) :
    (compProblem f g).dom = {x : X | x ∈ g.dom ∧ ∀ y ∈ g.toMultifunction x, y ∈ f.dom} :=
  compProblem_toMultifunction_dom f g
/-- Left identity law for `compProblem` with `Problem.idBaire`. -/
theorem compProblem_idBaire_left {X : Type*} {g : Problem X (ℕ → ℕ)}
    (hgY : g.ρY = Representation.idBaire) : compProblem Problem.idBaire g = g := by
  refine Problem.ext rfl hgY.symm (Multifunction.ext fun x y ↦ ?_)
  simp only [mem_compProblem_toMultifunction_iff, Problem.dom_eq, Problem.idBaire_toMultifunction,
    Multifunction.id_dom, Set.mem_univ, implies_true, true_and, Multifunction.mem_id_iff,
    Multifunction.mem_dom_iff]
  exact ⟨fun ⟨_, y', hy', hyy'⟩ ↦ hyy' ▸ hy', fun hy ↦ ⟨⟨y, hy⟩, y, hy, rfl⟩⟩
/-- Right identity law for `compProblem` with `Problem.idBaire`. -/
theorem compProblem_idBaire_right {Y : Type*} {f : Problem (ℕ → ℕ) Y}
    (hfX : f.ρX = Representation.idBaire) : compProblem f Problem.idBaire = f := by
  refine Problem.ext hfX.symm rfl (Multifunction.ext fun x y ↦ ?_)
  simp only [mem_compProblem_toMultifunction_iff, Problem.dom_eq, Problem.idBaire_toMultifunction,
    Multifunction.id_dom, Set.mem_univ, Multifunction.mem_id_iff, forall_eq, exists_eq_left,
    true_and, Multifunction.mem_dom_iff]
  exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨⟨y, hy⟩, hy⟩⟩
/-- Associativity of sequential problem composition `compProblem`. -/
theorem compProblem_assoc {X Y Z W : Type*}
    (h : Problem Z W) (f : Problem Y Z) (g : Problem X Y) :
    compProblem h (compProblem f g) = compProblem (compProblem h f) g := by
  refine Problem.ext rfl rfl (Multifunction.ext fun x w ↦ ?_)
  simp only [mem_compProblem_toMultifunction_iff, Problem.dom_eq, compProblem_toMultifunction_dom,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨hxg, hgf⟩, hfgh, z, ⟨_, _, y, hyx, hzy⟩, hwz⟩ ↦
    ⟨hxg, fun y' hy' ↦ ⟨hgf y' hy', fun z' hz' ↦ hfgh z' ⟨hxg, hgf, y', hy', hz'⟩⟩,
      y, hyx, hgf y hyx, fun z' hz' ↦ hfgh z' ⟨hxg, hgf, y, hyx, hz'⟩, z, hzy, hwz⟩,
    fun ⟨hxg, hsub, y, hyx, _, _, z, hzy, hwz⟩ ↦
      let hgf := fun y' hy' ↦ (hsub y' hy').1
      ⟨⟨hxg, hgf⟩, fun z' ⟨_, _, y', hy'x, hz'y'⟩ ↦ (hsub y' hy'x).2 z' hz'y',
        z, ⟨hxg, hgf, y, hyx, hzy⟩, hwz⟩⟩

/-- Strict computable strong Weihrauch reducibility ($f <_{\mathrm{sW}} g$). -/
def StrongWeihrauchStrictLt {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) : Prop :=
  StrongWeihrauchReducible f g ∧ ¬ StrongWeihrauchReducible g f
/-- Definitional equality for `StrongWeihrauchStrictLt`. -/
theorem strongWeihrauchStrictLt_def {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    StrongWeihrauchStrictLt f g =
      (StrongWeihrauchReducible f g ∧ ¬ StrongWeihrauchReducible g f) := by rfl
/-- Unfolded characterization of `StrongWeihrauchStrictLt`. -/
@[simp, grind =] theorem strongWeihrauchStrictLt_iff {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    StrongWeihrauchStrictLt f g ↔
      StrongWeihrauchReducible f g ∧ ¬ StrongWeihrauchReducible g f := Iff.rfl

end MeetAndComp

section Cylinders

/-- A computational problem $f$ is a cylinder if for every Baire-space problem $g$,
$g \le_{\mathrm{W}} f \iff g \le_{\mathrm{sW}} f$. -/
def IsCylinder {X Y : Type*} (f : Problem X Y) : Prop :=
  ∀ g : Problem (ℕ → ℕ) (ℕ → ℕ), WeihrauchReducible g f ↔ StrongWeihrauchReducible g f
/-- Definitional equality for `IsCylinder`. -/
theorem isCylinder_def {X Y : Type*} (f : Problem X Y) : IsCylinder f =
    ∀ g : Problem (ℕ → ℕ) (ℕ → ℕ), WeihrauchReducible g f ↔ StrongWeihrauchReducible g f := by rfl
/-- Unfolded characterization of `IsCylinder`. -/
@[simp, grind =] theorem isCylinder_iff {X Y : Type*} {f : Problem X Y} : IsCylinder f ↔
    ∀ g : Problem (ℕ → ℕ) (ℕ → ℕ), WeihrauchReducible g f ↔ StrongWeihrauchReducible g f :=
  Iff.rfl
/-- Universe-polymorphic elimination for `IsCylinder`. -/
theorem IsCylinder.weihrauchReducible_iff_strongWeihrauchReducible {X Y U V : Type*}
    {f : Problem X Y} (hf : IsCylinder f) (g : Problem U V) :
    WeihrauchReducible g f ↔ StrongWeihrauchReducible g f := by
  rw [← weihrauchReducible_toBaire_left, ← strongWeihrauchReducible_toBaire_left]
  exact hf g.toBaire
/-- `IsCylinder` is invariant under computable strong Weihrauch equivalence. -/
theorem StrongWeihrauchEquiv.isCylinder_iff {X Y U V : Type*}
    {f : Problem X Y} {h : Problem U V} (heq : StrongWeihrauchEquiv f h) :
    IsCylinder f ↔ IsCylinder h := by
  simp only [Papers.arxiv_2402_13163.isCylinder_iff]
  refine forall_congr' fun g ↦ ?_
  rw [show WeihrauchReducible g f ↔ WeihrauchReducible g h from
      ⟨fun hg ↦ hg.trans heq.weihrauchEquiv.1, fun hg ↦ hg.trans heq.weihrauchEquiv.2⟩,
    show StrongWeihrauchReducible g f ↔ StrongWeihrauchReducible g h from
      ⟨fun hg ↦ hg.trans heq.1, fun hg ↦ hg.trans heq.2⟩]

private lemma weihrauchReducible_idBaire_prod {X Y : Type*} (f : Problem X Y) :
    WeihrauchReducible (Problem.idBaire.prod f) f := by
  have hcK := isType2Computable_some_pair
    (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_fstStream)
    isType2Computable_sndStream
  refine weihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ Part.some (sndStream p),
      fun pr ↦ Part.some (pairStream (fstStream (fstStream pr)) (sndStream pr)),
      isType2Computable_sndStream, hcK, fun p qx hqxp ⟨qy₀, hqy₀⟩ ↦ ?_⟩
  obtain ⟨hqp, hxp⟩ := Representation.mem_prod_iff.mp hqxp
  rw [← fstStream_eq_evenSubseq] at hqp; rw [← sndStream_eq_oddSubseq] at hxp
  have hq_eq : qx.1 = fstStream p := by simpa using hqp
  exact ⟨sndStream p, Part.mem_some _, qx.2, hxp, ⟨qy₀.2, hqy₀.2⟩, fun r y hyr hyx ↦
    ⟨pairStream (fstStream p) r, by simp, (qx.1, y), by simp [hq_eq, hyr], by simp [hyx]⟩⟩
/-- Characterization of cylinders via parallel product with `Problem.idBaire`: $f$ is a cylinder
if and only if $\mathrm{id}_{\mathbb{N}^\mathbb{N}} \times f \le_{\mathrm{sW}} f$. -/
theorem isCylinder_iff_idBaire_prod_strongWeihrauchReducible {X Y : Type*} {f : Problem X Y} :
    IsCylinder f ↔ StrongWeihrauchReducible (Problem.idBaire.prod f) f := by
  refine ⟨fun hf ↦ (hf.weihrauchReducible_iff_strongWeihrauchReducible
      (Problem.idBaire.prod f)).mp (weihrauchReducible_idBaire_prod f),
    fun hs g ↦ ⟨fun hgf ↦ ?_, StrongWeihrauchReducible.weihrauchReducible⟩⟩
  obtain ⟨Hs, Ks, hcHs, hcKs, hpts⟩ := strongWeihrauchReducible_iff_pointwise.mp hs
  obtain ⟨Hg, Kg, hcHg, hcKg, hptg⟩ := weihrauchReducible_iff_pointwise.mp hgf
  let H : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun p ↦ ((PFun.id (ℕ → ℕ) p).bind fun p₁ ↦ (Hg p).map fun hp ↦ pairStream p₁ hp).bind Hs
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨H, fun r ↦ (Ks r).bind Kg, hcHs.comp (IsType2Computable.id.pair hcHg), hcKg.comp hcKs,
      fun p u hup hne ↦ ?_⟩
  obtain ⟨hp, hhp, x, hxp, ⟨y₀, hy₀⟩, hKg⟩ := hptg hup hne
  obtain ⟨hp', hhp', x', hx'p, hne', hKs⟩ :=
    hpts (by simp [hxp] : (p, x) ∈ (Problem.idBaire.prod f).ρX (pairStream p hp))
      ⟨(p, y₀), by simp [hy₀]⟩
  have hhp'_H : hp' ∈ H p := Part.mem_bind_iff.mpr ⟨pairStream p hp,
    Part.mem_bind_iff.mpr ⟨p, Part.mem_some p, (Part.mem_map_iff _).mpr ⟨hp, hhp, rfl⟩⟩, hhp'⟩
  refine ⟨hp', hhp'_H, x', hx'p, hne', fun r' y' hy'r hy'x ↦ ?_⟩
  obtain ⟨pr, hpr, py, hpyr, hpy_rel⟩ := hKs hy'r hy'x
  obtain ⟨hp_eq, hy_rel⟩ : py.1 = p ∧ py.2 ∈ f.toMultifunction x := by simpa using hpy_rel
  obtain ⟨hp_fst, hy_snd⟩ := Representation.mem_prod_iff.mp hpyr
  rw [← fstStream_eq_evenSubseq] at hp_fst; rw [← sndStream_eq_oddSubseq] at hy_snd
  have hpr_fst : fstStream pr = p :=
    (by simpa using hp_fst : py.1 = fstStream pr).symm.trans hp_eq
  obtain ⟨q, hq, v, hvq, hvu⟩ := hKg hy_snd hy_rel
  rw [← hpr_fst, pairStream_fstStream_sndStream] at hq
  exact ⟨q, Part.mem_bind_iff.mpr ⟨pr, hpr, hq⟩, v, hvq, hvu⟩
/-- The Baire-space identity problem `Problem.idBaire` is a cylinder. -/
theorem isCylinder_idBaire : IsCylinder Problem.idBaire := by
  rw [isCylinder_iff_idBaire_prod_strongWeihrauchReducible]
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
      fun p qx hqxp _ ↦ ?_⟩
  obtain ⟨hq, hx⟩ := Representation.mem_prod_iff.mp hqxp
  have hq' : qx.1 = evenSubseq p := by simpa using hq
  have hx' : qx.2 = oddSubseq p := by simpa using hx
  refine ⟨p, Part.mem_some p, p, by simp, ⟨p, by simp⟩, fun r y hyr hyp ↦ ?_⟩
  obtain rfl : y = r := by simpa using hyr
  obtain rfl : y = p := by simpa using hyp
  exact ⟨y, Part.mem_some y, qx, by simp [hq', hx'], by simp [Prod.ext_iff, hq', hx']⟩
end Cylinders

section JoinIrreducibleAndFractals
/-- Join-irreducibility of a computable Weihrauch degree $d \in \mathrm{WeihrauchDegree}$. -/
def IsJoinIrreducibleDegree (d : WeihrauchDegree) : Prop :=
  d ≠ ⊥ ∧ ∀ a b : WeihrauchDegree, d = a ⊔ b → d = a ∨ d = b
/-- Definitional equality for `IsJoinIrreducibleDegree`. -/
theorem isJoinIrreducibleDegree_def (d : WeihrauchDegree) : IsJoinIrreducibleDegree d =
    (d ≠ ⊥ ∧ ∀ a b : WeihrauchDegree, d = a ⊔ b → d = a ∨ d = b) := by rfl
/-- Unfolded characterization of `IsJoinIrreducibleDegree`. -/
@[simp, grind =] theorem isJoinIrreducibleDegree_iff {d : WeihrauchDegree} :
    IsJoinIrreducibleDegree d ↔ d ≠ ⊥ ∧ ∀ a b : WeihrauchDegree, d = a ⊔ b → d = a ∨ d = b :=
  Iff.rfl
/-- In `WeihrauchDegree`, join-irreducibility coincides with join primality. -/
theorem isJoinIrreducibleDegree_iff_le_sup {d : WeihrauchDegree} :
    IsJoinIrreducibleDegree d ↔ d ≠ ⊥ ∧ ∀ a b : WeihrauchDegree, d ≤ a ⊔ b → d ≤ a ∨ d ≤ b := by
  refine ⟨fun ⟨hne, hjoin⟩ ↦ ⟨hne, fun a b hle ↦ ?_⟩,
    fun ⟨hne, hprime⟩ ↦ ⟨hne, fun a b heq ↦ ?_⟩⟩
  · have hdecomp : d = (d ⊓ a) ⊔ (d ⊓ b) := by rw [← inf_sup_left, inf_eq_left.mpr hle]
    exact (hjoin (d ⊓ a) (d ⊓ b) hdecomp).imp (fun h ↦ inf_eq_left.mp h.symm)
      (fun h ↦ inf_eq_left.mp h.symm)
  · exact (hprime a b heq.le).imp (fun h ↦ le_antisymm h (le_sup_left.trans heq.ge))
      (fun h ↦ le_antisymm h (le_sup_right.trans heq.ge))
/-- Join-irreducibility of a computational problem $f$. -/
def IsJoinIrreducibleProblem {X Y : Type*} (f : Problem X Y) : Prop :=
  f.dom.Nonempty ∧ ∀ g₀ g₁ : Problem (ℕ → ℕ) (ℕ → ℕ),
    WeihrauchEquiv f (g₀.coprod g₁) → WeihrauchEquiv f g₀ ∨ WeihrauchEquiv f g₁
/-- Definitional equality for `IsJoinIrreducibleProblem`. -/
theorem isJoinIrreducibleProblem_def {X Y : Type*} (f : Problem X Y) :
    IsJoinIrreducibleProblem f = (f.dom.Nonempty ∧ ∀ g₀ g₁ : Problem (ℕ → ℕ) (ℕ → ℕ),
      WeihrauchEquiv f (g₀.coprod g₁) → WeihrauchEquiv f g₀ ∨ WeihrauchEquiv f g₁) := by rfl
/-- Unfolded characterization of `IsJoinIrreducibleProblem`. -/
@[grind =] theorem isJoinIrreducibleProblem_iff {X Y : Type*} {f : Problem X Y} :
    IsJoinIrreducibleProblem f ↔ f.dom.Nonempty ∧ ∀ g₀ g₁ : Problem (ℕ → ℕ) (ℕ → ℕ),
      WeihrauchEquiv f (g₀.coprod g₁) → WeihrauchEquiv f g₀ ∨ WeihrauchEquiv f g₁ := Iff.rfl
/-- A computational problem is join-irreducible iff its Weihrauch degree is join-irreducible. -/
theorem isJoinIrreducibleDegree_degree_iff {X Y : Type*} {f : Problem X Y} :
    IsJoinIrreducibleDegree f.degree ↔ IsJoinIrreducibleProblem f := by
  have hbot : f.degree ≠ (⊥ : WeihrauchDegree) ↔ f.dom.Nonempty :=
    (not_congr degree_eq_bot_iff).trans Set.nonempty_iff_ne_empty.symm
  rw [isJoinIrreducibleDegree_iff, isJoinIrreducibleProblem_iff, hbot]
  refine and_congr_right fun _ ↦ ⟨fun hd g₀ g₁ heq ↦ ?_, fun hf a b heq ↦ ?_⟩
  · have hdeg : f.degree = g₀.degree ⊔ g₁.degree := by
      rw [← Problem.degree_coprod, Problem.degree_eq_degree_iff]; exact heq
    exact (hd g₀.degree g₁.degree hdeg).imp Problem.degree_eq_degree_iff.mp
      Problem.degree_eq_degree_iff.mp
  · obtain ⟨g₀, rfl⟩ := exists_baire_degree_eq a; obtain ⟨g₁, rfl⟩ := exists_baire_degree_eq b
    rw [← Problem.degree_coprod, Problem.degree_eq_degree_iff] at heq
    exact (hf g₀ g₁ heq).imp Problem.degree_eq_degree_iff.mpr Problem.degree_eq_degree_iff.mpr
/-- `IsJoinIrreducibleProblem` is preserved under computable Weihrauch equivalence. -/
theorem IsJoinIrreducibleProblem.congr {X Y U V : Type*} {f : Problem X Y} {g : Problem U V}
    (hf : IsJoinIrreducibleProblem f) (heq : WeihrauchEquiv f g) :
    IsJoinIrreducibleProblem g := by
  rwa [← isJoinIrreducibleDegree_degree_iff, ← Problem.degree_eq_degree_iff.mpr heq,
    isJoinIrreducibleDegree_degree_iff]
private def uliftBaire.{u, v} (g : Problem (ℕ → ℕ) (ℕ → ℕ)) :
    Problem (ULift.{u} (ℕ → ℕ)) (ULift.{v} (ℕ → ℕ)) :=
  ⟨⟨fun p ↦ Part.some (ULift.up p), fun ⟨p⟩ ↦ ⟨p, Part.mem_some _⟩⟩,
   ⟨fun q ↦ Part.some (ULift.up q), fun ⟨q⟩ ↦ ⟨q, Part.mem_some _⟩⟩,
   ⟨fun x ↦ ULift.up '' g.toBaire.toMultifunction x.down⟩⟩
private lemma degree_uliftBaire.{u, v} (g : Problem (ℕ → ℕ) (ℕ → ℕ)) :
    (uliftBaire.{u, v} g).degree = g.degree := by
  have htb : (uliftBaire.{u, v} g).toBaire = g.toBaire := by
    refine Problem.ext rfl rfl (Multifunction.ext fun p q ↦ ?_)
    simp only [Problem.mem_toBaire_toMultifunction_iff, uliftBaire, Part.mem_some_iff,
      exists_eq_left, Set.image_nonempty, Set.mem_image, ULift.up.injEq, exists_eq_right,
      and_iff_right_iff_imp]
    exact fun hq ↦ ⟨q, hq⟩
  rw [Problem.degree_def, htb, ← Problem.degree_def]
/-- Distributive-lattice coproduct upper-bound characterization of `IsJoinIrreducibleProblem`. -/
theorem isJoinIrreducibleProblem_iff_coprod.{u₁, u₂, u₃, u₄, u₅, u₆}
    {X : Type u₁} {Y : Type u₂} {f : Problem X Y} :
    IsJoinIrreducibleProblem f ↔ f.dom.Nonempty ∧
      ∀ {U₀ : Type u₃} {V₀ : Type u₄} {U₁ : Type u₅} {V₁ : Type u₆}
        (g₀ : Problem U₀ V₀) (g₁ : Problem U₁ V₁),
        WeihrauchReducible f (g₀.coprod g₁) →
          WeihrauchReducible f g₀ ∨ WeihrauchReducible f g₁ := by
  have hbot : f.degree ≠ (⊥ : WeihrauchDegree) ↔ f.dom.Nonempty :=
    (not_congr degree_eq_bot_iff).trans Set.nonempty_iff_ne_empty.symm
  rw [← isJoinIrreducibleDegree_degree_iff, isJoinIrreducibleDegree_iff_le_sup, hbot]
  refine and_congr_right fun _ ↦ ⟨fun hd {U₀ V₀ U₁ V₁} g₀ g₁ hle ↦ ?_, fun hcop a b hle ↦ ?_⟩
  · have hdeg : f.degree ≤ g₀.degree ⊔ g₁.degree := by
      rw [← Problem.degree_coprod, Problem.degree_le_degree_iff]; exact hle
    exact (hd g₀.degree g₁.degree hdeg).imp Problem.degree_le_degree_iff.mp
      Problem.degree_le_degree_iff.mp
  · obtain ⟨g₀, rfl⟩ := exists_baire_degree_eq a; obtain ⟨g₁, rfl⟩ := exists_baire_degree_eq b
    have hd₀ := degree_uliftBaire.{u₃, u₄} g₀; have hd₁ := degree_uliftBaire.{u₅, u₆} g₁
    rw [← hd₀, ← hd₁, ← Problem.degree_coprod, Problem.degree_le_degree_iff] at hle
    exact (hcop (uliftBaire.{u₃, u₄} g₀) (uliftBaire.{u₅, u₆} g₁) hle).imp
      (fun h₀ ↦ hd₀ ▸ Problem.degree_le_degree_iff.mpr h₀)
      (fun h₁ ↦ hd₁ ▸ Problem.degree_le_degree_iff.mpr h₁)
/-- A Baire-space problem $f$ is a fractal if $\mathrm{dom}(f) \neq \emptyset$ and for every
$\sigma \in \mathbb{N}^{<\mathbb{N}}$, $f \equiv_{\mathrm{W}} f|_{X_\sigma}$ where
$X_\sigma = \mathrm{PiNat.wordCylinder}\ \sigma$. -/
def IsBaireFractal (f : Problem (ℕ → ℕ) (ℕ → ℕ)) : Prop :=
  f.dom.Nonempty ∧ ∀ σ : List ℕ, WeihrauchEquiv f (restrictDom f (PiNat.wordCylinder σ))
/-- Definitional equality for `IsBaireFractal`. -/
theorem isBaireFractal_def (f : Problem (ℕ → ℕ) (ℕ → ℕ)) : IsBaireFractal f =
    (f.dom.Nonempty ∧ ∀ σ : List ℕ, WeihrauchEquiv f (restrictDom f (PiNat.wordCylinder σ))) := by
  rfl
/-- Unfolded characterization of `IsBaireFractal`. -/
@[simp, grind =] theorem isBaireFractal_iff {f : Problem (ℕ → ℕ) (ℕ → ℕ)} : IsBaireFractal f ↔
    f.dom.Nonempty ∧ ∀ σ : List ℕ, WeihrauchEquiv f (restrictDom f (PiNat.wordCylinder σ)) :=
  Iff.rfl
private lemma fractal_coprod_branch {f : Problem (ℕ → ℕ) (ℕ → ℕ)}
    {M₀ M₁ : Multifunction (ℕ → ℕ) (ℕ → ℕ)} (hX : f.ρX = Representation.idBaire)
    (hf : IsBaireFractal f) (hred : WeihrauchReducible f
      (Problem.coprod ⟨Representation.idBaire, Representation.idBaire, M₀⟩
        ⟨Representation.idBaire, Representation.idBaire, M₁⟩)) :
    WeihrauchReducible f ⟨Representation.idBaire, Representation.idBaire, M₀⟩ ∨
      WeihrauchReducible f ⟨Representation.idBaire, Representation.idBaire, M₁⟩ := by
  obtain ⟨H, K, hcH, hcK, hpt⟩ := weihrauchReducible_iff_pointwise.mp hred
  obtain ⟨p₀, hp₀⟩ := hf.1
  obtain ⟨r₀, hr₀, s₀, hs₀, _, _⟩ := hpt (by simp [hX] : p₀ ∈ f.ρX p₀) hp₀
  obtain ⟨m, hm⟩ := hcH.isType2Continuous.exists_cylinder_eq_of_mem hr₀ 1
  let σ : List ℕ := prefixWord p₀ m
  have hcyl : ∀ ⦃p : ℕ → ℕ⦄, p ∈ PiNat.wordCylinder σ → p ∈ PiNat.cylinder p₀ m :=
    fun p hp ↦ PiNat.mem_cylinder_iff.mpr fun i hi ↦ by
      have hi' : i < σ.length := by simpa [σ] using hi
      exact (PiNat.mem_wordCylinder_iff.mp hp i hi').trans (getElem_prefixWord p₀ m i hi')
  let H' : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦ (H p).bind fun r ↦ Part.some (tailStream r)
  have hcH' : IsType2Computable H' := isType2Computable_tailStream.comp hcH
  let Ktag : ℕ → (ℕ → ℕ) →. (ℕ → ℕ) := fun b pr ↦
    K (pairStream (fstStream pr) (prependTag b (sndStream pr)))
  have hcKtag : ∀ b : ℕ, IsType2Computable (Ktag b) := fun b ↦
    isType2Computable_comp_some K hcK (isType2Computable_some_pair isType2Computable_fstStream
      (isType2Computable_some_comp (isType2Computable_prependTag b) isType2Computable_sndStream))
  rcases Representation.mem_sum_iff.mp hs₀ with ⟨hr₀_tag, _, _, _⟩ | ⟨hr₀_tag, _, _, _⟩
  · left
    refine (hf.2 σ).1.trans (weihrauchReducible_iff_pointwise.mpr
      ⟨H', Ktag 0, hcH', hcKtag 0, fun p x hxp ⟨y₀, hy₀⟩ ↦ ?_⟩)
    obtain rfl : x = p := by simpa [hX] using hxp
    obtain ⟨hpσ, hy₀f⟩ := mem_restrictDom_toMultifunction_iff.mp hy₀
    obtain ⟨r, hr, s, hsr, hnes, hK⟩ := hpt (by simp [hX] : x ∈ f.ρX x) ⟨y₀, hy₀f⟩
    have hr0 : r 0 = 0 := (hm x (hcyl hpσ) r hr 0 Nat.zero_lt_one).trans hr₀_tag
    rcases (by simpa [← tailStream_eq_tailSeq] using hsr :
        (r 0 = 0 ∧ s = Sum.inl (tailStream r)) ∨ (r 0 = 1 ∧ s = Sum.inr (tailStream r))) with
      ⟨_, rfl⟩ | ⟨hr1, _⟩
    · obtain ⟨_, v₀, hv₀, _⟩ := hnes
      refine ⟨tailStream r, Part.mem_bind_iff.mpr ⟨r, hr, Part.mem_some _⟩,
        tailStream r, by simp, ⟨v₀, hv₀⟩, fun t₀ v₀' hv₀t hv₀u ↦ ?_⟩
      obtain rfl : v₀' = t₀ := by simpa using hv₀t
      obtain ⟨q, hq, y, hyq, hyf⟩ := @hK (prependTag 0 v₀') (Sum.inl v₀') (by simp)
        (by simp [hv₀u])
      exact ⟨q, by simpa [Ktag] using hq, y, by rwa [restrictDom_ρY],
        mem_restrictDom_toMultifunction_iff.mpr ⟨hpσ, hyf⟩⟩
    · omega
  · right
    refine (hf.2 σ).1.trans (weihrauchReducible_iff_pointwise.mpr
      ⟨H', Ktag 1, hcH', hcKtag 1, fun p x hxp ⟨y₀, hy₀⟩ ↦ ?_⟩)
    obtain rfl : x = p := by simpa [hX] using hxp
    obtain ⟨hpσ, hy₀f⟩ := mem_restrictDom_toMultifunction_iff.mp hy₀
    obtain ⟨r, hr, s, hsr, hnes, hK⟩ := hpt (by simp [hX] : x ∈ f.ρX x) ⟨y₀, hy₀f⟩
    have hr1 : r 0 = 1 := (hm x (hcyl hpσ) r hr 0 Nat.zero_lt_one).trans hr₀_tag
    rcases (by simpa [← tailStream_eq_tailSeq] using hsr :
        (r 0 = 0 ∧ s = Sum.inl (tailStream r)) ∨ (r 0 = 1 ∧ s = Sum.inr (tailStream r))) with
      ⟨hr0, _⟩ | ⟨_, rfl⟩
    · omega
    · obtain ⟨_, v₁, hv₁, _⟩ := hnes
      refine ⟨tailStream r, Part.mem_bind_iff.mpr ⟨r, hr, Part.mem_some _⟩,
        tailStream r, by simp, ⟨v₁, hv₁⟩, fun t₁ v₁' hv₁t hv₁u ↦ ?_⟩
      obtain rfl : v₁' = t₁ := by simpa using hv₁t
      obtain ⟨q, hq, y, hyq, hyf⟩ := @hK (prependTag 1 v₁') (Sum.inr v₁') (by simp)
        (by simp [hv₁u])
      exact ⟨q, by simpa [Ktag] using hq, y, by rwa [restrictDom_ρY],
        mem_restrictDom_toMultifunction_iff.mpr ⟨hpσ, hyf⟩⟩
/-- Every Baire-space fractal equipped with `Representation.idBaire` on its input space is
join-irreducible. -/
theorem IsBaireFractal.isJoinIrreducibleProblem {f : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hX : f.ρX = Representation.idBaire) (hf : IsBaireFractal f) :
    IsJoinIrreducibleProblem f := by
  refine ⟨hf.1, fun g₀ g₁ heq ↦ ?_⟩
  have hred : WeihrauchReducible f (g₀.toBaire.coprod g₁.toBaire) :=
    heq.1.trans (coprod_weihrauchReducible_iff.mpr
      ⟨(weihrauchEquiv_toBaire g₀).1.trans (weihrauchReducible_coprod_left _ _),
        (weihrauchEquiv_toBaire g₁).1.trans (weihrauchReducible_coprod_right _ _)⟩)
  exact (fractal_coprod_branch hX hf hred).imp
    (fun h₀ ↦ ⟨h₀.trans (weihrauchEquiv_toBaire g₀).2,
      (weihrauchReducible_coprod_left g₀ g₁).trans heq.2⟩)
    (fun h₁ ↦ ⟨h₁.trans (weihrauchEquiv_toBaire g₁).2,
      (weihrauchReducible_coprod_right g₀ g₁).trans heq.2⟩)
end JoinIrreducibleAndFractals
end Papers.arxiv_2402_13163
