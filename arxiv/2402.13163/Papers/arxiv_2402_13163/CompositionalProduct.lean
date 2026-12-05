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
public import Papers.arxiv_2402_13163.ContinuousEnum

import PaperLib.Computability.Weihrauch.Jump

/-!
# Compositional Product and Properties of the Brattka–Gherardi–Marcone Jump

This module formalizes the compositional product $f * g$, its $n$-fold iteration $f^{[n]}$, its
greatest-element characterization over sequential compositions, its monotonicity, identity, and
associativity laws, and the structural properties and counterexamples for the
Brattka–Gherardi–Marcone (BGM) jump operator $f \mapsto f'$ under standard Lean axioms for
Andrews, Lempp, Marcone, Miller, and Valenti, *A jump operator on the Weihrauch degrees*
(`arXiv:2402.13163v2`):

- Compositional product `compProd` ($f * g$) via the continuous enumeration `evalCont`, its
  representability by sequential composition `compProblem`, and `isGreatest_compProd_degree`.
- Monotonicity (`weihrauchReducible_compProd`, `weihrauchEquiv_compProd`), two-sided identity
  laws with `Problem.idBaire`, self-embedding above computable-input factors, associativity
  (`weihrauchEquiv_compProd_assoc`), and $n$-fold compositional product
  `compProdIter` ($f^{[n]}$).
- BGM jump properties: $f' \le_{\mathrm{W}} f * \lim$, constant-zero counterexample
  `constZeroProblem` showing $c' \equiv_{\mathrm{sW}} c$ and
  $\mathrm{id}' \equiv_{\mathrm{W}} \lim$ while $\mathrm{id}' \not\le_{\mathrm{W}} c'$ and
  $(c * \lim) \not\le_{\mathrm{W}} c'$, and weak monotonicity of `Problem.jump` on strong
  Weihrauch reducibility (`strongWeihrauchReducible_jump_of_strongWeihrauchReducible`).

## Main declarations

- `Papers.arxiv_2402_13163.compProd`, `Papers.arxiv_2402_13163.compProdIter`.
- `Papers.arxiv_2402_13163.weihrauchReducible_compProblem_compProd`,
  `Papers.arxiv_2402_13163.exists_compProblem_weihrauchEquiv_compProd`,
  `Papers.arxiv_2402_13163.isGreatest_compProd_degree`.
- `Papers.arxiv_2402_13163.weihrauchReducible_compProd`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_compProd`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_compProd_idBaire_right`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_compProd_idBaire_left`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_compProd_assoc`.
- `Papers.arxiv_2402_13163.weihrauchReducible_jump_compProd_lim`,
  `Papers.arxiv_2402_13163.constZeroProblem`,
  `Papers.arxiv_2402_13163.strongWeihrauchEquiv_jump_constZeroProblem`,
  `Papers.arxiv_2402_13163.strongWeihrauchEquiv_jump_idBaire_lim`,
  `Papers.arxiv_2402_13163.not_weihrauchReducible_jump_idBaire_jump_constZeroProblem`,
  `Papers.arxiv_2402_13163.exists_not_weihrauchReducible_compProd_lim_jump`,
  `Papers.arxiv_2402_13163.strongWeihrauchReducible_jump_of_strongWeihrauchReducible`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 2
  `\label{sec:background}`, lines 261–319): compositional product $f * g$, iterated compositional
  product $f^{[n]}$, BGM jump $f'$, $f' \le_{\mathrm{W}} f * \lim$, constant-zero counterexamples
  for $f'$, and strong-Weihrauch monotonicity of $f'$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability
open scoped Topology

section Helpers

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

private lemma isType2Computable_map_some {f : (ℕ → ℕ) → (ℕ → ℕ)} {G : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hf : IsType2Computable (fun q ↦ Part.some (f q))) (hG : IsType2Computable G) :
    IsType2Computable (fun p ↦ (G p).map f) := by
  have h := hf.comp hG
  rwa [show (fun p ↦ (G p).bind fun q ↦ Part.some (f q)) = fun p ↦ (G p).map f from
    funext fun _ ↦ Part.ext fun _ ↦ by simp [eq_comm]] at h

private lemma isType2Computable_some_pair {f g : (ℕ → ℕ) → (ℕ → ℕ)}
    (hf : IsType2Computable (fun p ↦ Part.some (f p)))
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ Part.some (pairStream (f p) (g p))) := by
  have h := hf.pair hg
  rwa [show (fun p ↦ (Part.some (f p)).bind fun x ↦ (Part.some (g p)).map (pairStream x)) =
    fun p ↦ Part.some (pairStream (f p) (g p)) from funext fun _ ↦ by simp] at h

private lemma isType2Computable_pair_some_left {f : (ℕ → ℕ) → (ℕ → ℕ)}
    {G : (ℕ → ℕ) →. (ℕ → ℕ)} (hf : IsType2Computable (fun p ↦ Part.some (f p)))
    (hG : IsType2Computable G) :
    IsType2Computable (fun p ↦ (G p).map fun q ↦ pairStream (f p) q) := by
  have h := hf.pair hG
  rwa [show (fun p ↦ (Part.some (f p)).bind fun x ↦ (G p).map (pairStream x)) =
    fun p ↦ (G p).map fun q ↦ pairStream (f p) q from funext fun _ ↦ by simp] at h

private lemma isType2Computable_pair_some_right {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hF : IsType2Computable F)
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ (F p).map fun q ↦ pairStream q (g p)) := by
  have h := hF.pair hg
  rwa [show (fun p ↦ (F p).bind fun x ↦ (Part.some (g p)).map (pairStream x)) =
    fun p ↦ (F p).map fun q ↦ pairStream q (g p) from
    funext fun p ↦ Part.ext fun r ↦ by simp [eq_comm]] at h

private lemma isType2Computable_evalCont_of_some {f g : (ℕ → ℕ) → (ℕ → ℕ)}
    (hf : IsType2Computable (fun p ↦ Part.some (f p)))
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ evalCont (f p) (g p)) := by
  have h := isType2Computable_comp_some (fun pq ↦ evalCont (fstStream pq) (sndStream pq))
    isType2Computable_evalCont_pair (isType2Computable_some_pair hf hg)
  simpa only [fstStream_pairStream, sndStream_pairStream] using h

end Helpers

section CompositionalProduct

/-- Compositional product $f * g$ of two computational problems $f, g$, implemented via the
effective continuous enumeration `evalCont` on Baire space: on input $\langle p, x \rangle$ with
$x \in \mathrm{dom}(g^r)$ and $(\forall q \in g^r(x))\; \Gamma_p(q) \in \mathrm{dom}(f^r)$, it
outputs pairs $\langle y, w \rangle$ with $w \in g^r(x)$ and $y \in f^r(\Gamma_p(w))$. -/
def compProd {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun px ↦
    let p := fstStream px
    let x := sndStream px
    {yw : ℕ → ℕ | x ∈ g.toBaire.dom ∧
      (∀ q ∈ g.toBaire.toMultifunction x, ∃ u ∈ evalCont p q, u ∈ f.toBaire.dom) ∧
      sndStream yw ∈ g.toBaire.toMultifunction x ∧
      ∃ u ∈ evalCont p (sndStream yw), fstStream yw ∈ f.toBaire.toMultifunction u}⟩

/-- Definitional equality for `compProd`. -/
theorem compProd_def {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    compProd f g = ofBaireMulti ⟨fun px ↦
      let p := fstStream px
      let x := sndStream px
      {yw : ℕ → ℕ | x ∈ g.toBaire.dom ∧
        (∀ q ∈ g.toBaire.toMultifunction x, ∃ u ∈ evalCont p q, u ∈ f.toBaire.dom) ∧
        sndStream yw ∈ g.toBaire.toMultifunction x ∧
        ∃ u ∈ evalCont p (sndStream yw), fstStream yw ∈ f.toBaire.toMultifunction u}⟩ := by rfl

/-- Input representation of `compProd f g`. -/
@[simp, grind =] theorem compProd_ρX {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    (compProd f g).ρX = Representation.idBaire := by
  rw [compProd_def, ofBaireMulti_ρX]

/-- Output representation of `compProd f g`. -/
@[simp, grind =] theorem compProd_ρY {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    (compProd f g).ρY = Representation.idBaire := by
  rw [compProd_def, ofBaireMulti_ρY]

/-- Baire reflection fixes `compProd f g`. -/
@[simp, grind =] theorem toBaire_compProd {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    (compProd f g).toBaire = compProd f g :=
  toBaire_eq_self (compProd_ρX f g) (compProd_ρY f g)

/-- `compProd` depends only on the Baire reflection of its left factor. -/
@[simp, grind =] theorem compProd_toBaire_left {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) :
    compProd f.toBaire g = compProd f g := by
  simp [compProd_def]

/-- `compProd` depends only on the Baire reflection of its right factor. -/
@[simp, grind =] theorem compProd_toBaire_right {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) :
    compProd f g.toBaire = compProd f g := by
  simp [compProd_def]

/-- Membership characterization for `(compProd f g).toMultifunction px`. -/
@[simp, grind =] theorem mem_compProd_toMultifunction_iff {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} {px yw : ℕ → ℕ} :
    yw ∈ (compProd f g).toMultifunction px ↔
      sndStream px ∈ g.realizerDom ∧
      (∀ q ∈ g.toBaire.toMultifunction (sndStream px),
        ∃ u ∈ evalCont (fstStream px) q, u ∈ f.realizerDom) ∧
      sndStream yw ∈ g.toBaire.toMultifunction (sndStream px) ∧
      ∃ u ∈ evalCont (fstStream px) (sndStream yw),
        fstStream yw ∈ f.toBaire.toMultifunction u := by
  simp [compProd_def, Problem.dom_eq]

/-- Multi-function domain of `compProd f g`. -/
@[simp, grind =] theorem compProd_toMultifunction_dom {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) :
    (compProd f g).toMultifunction.dom =
      {px : ℕ → ℕ | sndStream px ∈ g.realizerDom ∧
        ∀ q ∈ g.toBaire.toMultifunction (sndStream px),
          ∃ u ∈ evalCont (fstStream px) q, u ∈ f.realizerDom} := by
  ext px
  simp only [Multifunction.mem_dom_iff, Set.nonempty_def, mem_compProd_toMultifunction_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hxg, hall, _, _⟩ ↦ ⟨hxg, hall⟩, fun ⟨hxg, hall⟩ ↦ ?_⟩
  have hne_g : (g.toBaire.toMultifunction (sndStream px)).Nonempty := by
    rw [← Multifunction.mem_dom_iff, toBaire_toMultifunction_dom]; exact hxg
  obtain ⟨w, hw⟩ := hne_g
  obtain ⟨u, hu, huf⟩ := hall w hw
  have hne_f : (f.toBaire.toMultifunction u).Nonempty := by
    rw [← Multifunction.mem_dom_iff, toBaire_toMultifunction_dom]; exact huf
  obtain ⟨y, hy⟩ := hne_f
  exact ⟨pairStream y w, hxg, hall, by simpa using hw, u, by simpa using hu, by simpa using hy⟩

/-- Input domain of `compProd f g`. -/
@[grind =] theorem compProd_dom {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    (compProd f g).dom =
      {px : ℕ → ℕ | sndStream px ∈ g.realizerDom ∧
        ∀ q ∈ g.toBaire.toMultifunction (sndStream px),
          ∃ u ∈ evalCont (fstStream px) q, u ∈ f.realizerDom} :=
  compProd_toMultifunction_dom f g

private lemma strongWeihrauchReducible_compProblem_toBaire {X Y Z : Type*}
    {f₀ : Problem Y Z} {g₀ : Problem X Y} (hY : g₀.ρY = f₀.ρX) :
    StrongWeihrauchReducible (compProblem f₀ g₀) (compProblem f₀.toBaire g₀.toBaire) := by
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
      fun p x hxp ⟨z₀, hz₀⟩ ↦ ?_⟩
  obtain ⟨hxg₀, hsub, y₀, hy₀g, hz₀f⟩ := mem_compProblem_toMultifunction_iff.mp hz₀
  have hxp' : x ∈ g₀.ρX p := by simpa [compProblem_ρX] using hxp
  obtain ⟨q₀, hq₀⟩ := g₀.ρY.exists_mem y₀
  have hq₀_mem : q₀ ∈ g₀.toBaire.toMultifunction p :=
    ⟨x, hxp', ⟨y₀, hy₀g⟩, y₀, hq₀, hy₀g⟩
  have hp_g : p ∈ g₀.toBaire.dom := by
    rw [Problem.dom_eq, Multifunction.mem_dom_iff]; exact ⟨q₀, hq₀_mem⟩
  have hsub_b : ∀ q ∈ g₀.toBaire.toMultifunction p, q ∈ f₀.toBaire.dom := by
    rintro q ⟨x', hx'p, _, y, hyq, hygx⟩
    have hx_eq : x' = x := Part.mem_unique hx'p hxp'
    subst hx_eq
    have hy_dom : y ∈ f₀.dom := hsub y hygx
    obtain ⟨z, hzf⟩ := (Multifunction.mem_dom_iff _).mp hy_dom
    obtain ⟨r, hr⟩ := f₀.ρY.exists_mem z
    rw [Problem.dom_eq, Multifunction.mem_dom_iff]
    exact ⟨r, y, hY ▸ hyq, ⟨z, hzf⟩, z, hr, hzf⟩
  obtain ⟨r₀, hr₀⟩ := (Multifunction.mem_dom_iff _).mp (hsub_b q₀ hq₀_mem)
  refine ⟨p, Part.mem_some p, p, by simp,
    ⟨r₀, mem_compProblem_toMultifunction_iff.mpr ⟨hp_g, hsub_b, q₀, hq₀_mem, hr₀⟩⟩,
    fun r v hvr hv_rel ↦ ?_⟩
  have hvr' : v = r := by simpa using hvr
  subst hvr'
  obtain ⟨_, _, q, hqg, hrf⟩ := mem_compProblem_toMultifunction_iff.mp hv_rel
  obtain ⟨x', hx'p, _, y, hyq, hygx⟩ := hqg
  have hx_eq : x' = x := Part.mem_unique hx'p hxp'
  subst hx_eq
  obtain ⟨y', hy'q, _, z, hzr, hzyf⟩ := hrf
  have hy_eq : y' = y := Part.mem_unique hy'q (hY ▸ hyq)
  subst hy_eq
  exact ⟨v, Part.mem_some v, z, by simpa [compProblem_ρY] using hzr,
    mem_compProblem_toMultifunction_iff.mpr ⟨hxg₀, hsub, y', hygx, hzyf⟩⟩

/-- Sequential composition of problems below `f` and `g` (with matching intermediate
representation `g₀.ρY = f₀.ρX`) Weihrauch reduces to the compositional product `compProd f g`. -/
theorem weihrauchReducible_compProblem_compProd {X Y Z U₁ V₁ U₂ V₂ : Type*}
    {f₀ : Problem Y Z} {g₀ : Problem X Y} {f : Problem U₁ V₁} {g : Problem U₂ V₂}
    (hY : g₀.ρY = f₀.ρX) (hf : WeihrauchReducible f₀ f) (hg : WeihrauchReducible g₀ g) :
    WeihrauchReducible (compProblem f₀ g₀) (compProd f g) := by
  refine (strongWeihrauchReducible_compProblem_toBaire hY).weihrauchReducible.trans ?_
  have hf' : WeihrauchReducible f₀.toBaire f.toBaire :=
    weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr hf)
  have hg' : WeihrauchReducible g₀.toBaire g.toBaire :=
    weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr hg)
  obtain ⟨Φf, Ψf, hcΦf, hcΨf, hptf⟩ :=
    (weihrauchReducible_baire_iff rfl rfl rfl rfl).mp hf'
  obtain ⟨Φg, Ψg, hcΦg, hcΨg, hptg⟩ :=
    (weihrauchReducible_baire_iff rfl rfl rfl rfl).mp hg'
  obtain ⟨γ, hcγ, hγ⟩ := exists_isType2Computable_evalCont_curry (hcΦf.comp hcΨg)
  let H : (ℕ → ℕ) →. (ℕ → ℕ) := fun x ↦ (Φg x).map fun x' ↦ pairStream (γ x) x'
  have hcH : IsType2Computable H := isType2Computable_pair_some_left hcγ hcΦg
  let K : (ℕ → ℕ) →. (ℕ → ℕ) := fun x_yw ↦
    ((Ψg (pairStream (fstStream x_yw) (sndStream (sndStream x_yw)))).map fun y ↦
      pairStream y (fstStream (sndStream x_yw))).bind Ψf
  have hcK₁ : IsType2Computable
      (fun x_yw ↦ Ψg (pairStream (fstStream x_yw) (sndStream (sndStream x_yw)))) :=
    isType2Computable_comp_some Ψg hcΨg (isType2Computable_some_pair isType2Computable_fstStream
      (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream))
  have hcK_mid : IsType2Computable (fun x_yw ↦
      (Ψg (pairStream (fstStream x_yw) (sndStream (sndStream x_yw)))).map fun y ↦
        pairStream y (fstStream (sndStream x_yw))) :=
    isType2Computable_pair_some_right hcK₁
      (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_sndStream)
  have hcK : IsType2Computable K := hcΨf.comp hcK_mid
  refine (weihrauchReducible_baire_iff (compProblem_ρX _ _) (compProblem_ρY _ _)
    (compProd_ρX f g) (compProd_ρY f g)).mpr ⟨H, K, hcH, hcK, fun x hx ↦ ?_⟩
  rw [compProblem_dom] at hx
  obtain ⟨hxg, hsub⟩ := hx
  obtain ⟨x', hx', hx'_dom, hKg⟩ := hptg x hxg
  have hx'_rdom : x' ∈ g.realizerDom := by
    rwa [← toBaire_toMultifunction_dom, ← Problem.dom_eq]
  have hpx_dom : pairStream (γ x) x' ∈ (compProd f g).dom := by
    rw [compProd_dom]
    refine ⟨by simpa using hx'_rdom, fun q hq ↦ ?_⟩
    simp only [sndStream_pairStream, fstStream_pairStream] at hq ⊢
    obtain ⟨y, hyΨ, hyg⟩ := hKg q hq
    obtain ⟨u, huΦ, huf_dom, _⟩ := hptf y (hsub y hyg)
    have hu_rdom : u ∈ f.realizerDom := by
      rwa [← toBaire_toMultifunction_dom, ← Problem.dom_eq]
    exact ⟨u, by rw [hγ]; exact Part.mem_bind_iff.mpr ⟨y, hyΨ, huΦ⟩, hu_rdom⟩
  refine ⟨pairStream (γ x) x', (Part.mem_map_iff _).mpr ⟨x', hx', rfl⟩, hpx_dom,
    fun yw hyw ↦ ?_⟩
  rw [mem_compProd_toMultifunction_iff, fstStream_pairStream, sndStream_pairStream] at hyw
  obtain ⟨_, _, hqg, u, hu_eval, huf⟩ := hyw
  obtain ⟨y, hyΨ, hyg⟩ := hKg (sndStream yw) hqg
  obtain ⟨u', hu'Φ, _, hKf⟩ := hptf y (hsub y hyg)
  have hu'_eval : u' ∈ evalCont (γ x) (sndStream yw) := by
    rw [hγ]; exact Part.mem_bind_iff.mpr ⟨y, hyΨ, hu'Φ⟩
  have hu_eq : u' = u := Part.mem_unique hu'_eval hu_eval
  subst hu_eq
  obtain ⟨z, hzΨ, hzf⟩ := hKf (fstStream yw) huf
  refine ⟨z, ?_, mem_compProblem_toMultifunction_iff.mpr ⟨hxg, hsub, y, hyg, hzf⟩⟩
  dsimp only [K]
  rw [fstStream_pairStream, sndStream_pairStream]
  exact Part.mem_bind_iff.mpr
    ⟨pairStream y (fstStream yw), (Part.mem_map_iff _).mpr ⟨y, hyΨ, rfl⟩, hzΨ⟩

/-- Sequential composition of `ofBaireMulti` problems below `f` and `g` reduces to `compProd f g`.
-/
theorem weihrauchReducible_compProblem_ofBaireMulti_compProd {U₁ V₁ U₂ V₂ : Type*}
    {M₁ M₂ : Multifunction (ℕ → ℕ) (ℕ → ℕ)}
    {f : Problem U₁ V₁} {g : Problem U₂ V₂}
    (hf : WeihrauchReducible (ofBaireMulti M₁) f)
    (hg : WeihrauchReducible (ofBaireMulti M₂) g) :
    WeihrauchReducible (compProblem (ofBaireMulti M₁) (ofBaireMulti M₂)) (compProd f g) :=
  weihrauchReducible_compProblem_compProd
    ((ofBaireMulti_ρY M₂).trans (ofBaireMulti_ρX M₁).symm) hf hg

/-- Every compositional product `compProd f g` is realized as (in fact equals) the sequential
composition `compProblem f₀ g₀` of two Baire-space problems $f_0 \le_{\mathrm{W}} f$ and
$g_0 \le_{\mathrm{W}} g$ equipped with `Representation.idBaire` (Westrick's decomposition). -/
theorem exists_compProblem_weihrauchEquiv_compProd {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) :
    ∃ f₀ g₀ : Problem (ℕ → ℕ) (ℕ → ℕ),
      f₀.ρX = Representation.idBaire ∧ f₀.ρY = Representation.idBaire ∧
      g₀.ρX = Representation.idBaire ∧ g₀.ρY = Representation.idBaire ∧
      WeihrauchReducible f₀ f ∧ WeihrauchReducible g₀ g ∧
      WeihrauchEquiv (compProd f g) (compProblem f₀ g₀) := by
  let g₀ : Problem (ℕ → ℕ) (ℕ → ℕ) := ofBaireMulti ⟨fun px ↦
    {pw : ℕ → ℕ | sndStream px ∈ g.toBaire.dom ∧ fstStream pw = fstStream px ∧
      sndStream pw ∈ g.toBaire.toMultifunction (sndStream px)}⟩
  let f₀ : Problem (ℕ → ℕ) (ℕ → ℕ) := ofBaireMulti ⟨fun pw ↦
    {yw : ℕ → ℕ | (∃ u ∈ evalCont (fstStream pw) (sndStream pw), u ∈ f.toBaire.dom) ∧
      sndStream yw = sndStream pw ∧
      ∃ u ∈ evalCont (fstStream pw) (sndStream pw),
        fstStream yw ∈ f.toBaire.toMultifunction u}⟩
  have hg₀_red : WeihrauchReducible g₀ g := by
    refine weihrauchReducible_toBaire_right.mp
      ((weihrauchReducible_baire_iff (ofBaireMulti_ρX _) (ofBaireMulti_ρY _) rfl rfl).mpr
        ⟨fun px ↦ Part.some (sndStream px),
          fun px_w ↦ Part.some (pairStream (fstStream (fstStream px_w)) (sndStream px_w)),
          isType2Computable_sndStream,
          isType2Computable_some_pair
            (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_fstStream)
            isType2Computable_sndStream,
          fun px ⟨pw, hmem⟩ ↦ ?_⟩)
    obtain ⟨hxg, _, hpw_g⟩ : sndStream px ∈ g.toBaire.dom ∧ fstStream pw = fstStream px ∧
        sndStream pw ∈ g.toBaire.toMultifunction (sndStream px) := by simpa [g₀] using hmem
    refine ⟨sndStream px, Part.mem_some _,
      by rw [Problem.dom_eq, Multifunction.mem_dom_iff]; exact ⟨sndStream pw, hpw_g⟩,
      fun w hw ↦ ⟨pairStream (fstStream px) w, ?_, ?_⟩⟩
    · simp only [fstStream_pairStream, sndStream_pairStream, Part.mem_some_iff]
    · simp only [ofBaireMulti_toMultifunction, Multifunction.coe_mk, Set.mem_ofPred_eq,
        fstStream_pairStream, sndStream_pairStream]
      exact ⟨hxg, trivial, hw⟩
  have hf₀_red : WeihrauchReducible f₀ f := by
    refine weihrauchReducible_toBaire_right.mp
      ((weihrauchReducible_baire_iff (ofBaireMulti_ρX _) (ofBaireMulti_ρY _) rfl rfl).mpr
        ⟨fun pw ↦ evalCont (fstStream pw) (sndStream pw),
          fun pw_y ↦ Part.some (pairStream (sndStream pw_y) (sndStream (fstStream pw_y))),
          isType2Computable_evalCont_pair,
          isType2Computable_some_pair isType2Computable_sndStream
            (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_fstStream),
          fun pw ⟨yw, hmem⟩ ↦ ?_⟩)
    obtain ⟨⟨u, hu, huf⟩, _, _⟩ :
        (∃ u ∈ evalCont (fstStream pw) (sndStream pw), u ∈ f.toBaire.dom) ∧
        sndStream yw = sndStream pw ∧
        ∃ u ∈ evalCont (fstStream pw) (sndStream pw),
          fstStream yw ∈ f.toBaire.toMultifunction u := by simpa [f₀] using hmem
    refine ⟨u, hu, huf, fun y hy ↦ ⟨pairStream y (sndStream pw), ?_, ?_⟩⟩
    · simp only [fstStream_pairStream, sndStream_pairStream, Part.mem_some_iff]
    · simp only [ofBaireMulti_toMultifunction, Multifunction.coe_mk, Set.mem_ofPred_eq,
        fstStream_pairStream, sndStream_pairStream]
      exact ⟨⟨u, hu, huf⟩, trivial, u, hu, hy⟩
  have heq : compProd f g = compProblem f₀ g₀ := by
    refine Problem.ext (by simp [g₀]) (by simp [f₀]) (Multifunction.ext fun px yw ↦ ?_)
    rw [mem_compProd_toMultifunction_iff, mem_compProblem_toMultifunction_iff]
    have hg₀_dom : ∀ px' : ℕ → ℕ, px' ∈ g₀.dom ↔ sndStream px' ∈ g.realizerDom := fun px' ↦ by
      simp only [g₀, Problem.dom_eq, ofBaireMulti_toMultifunction, Multifunction.mem_dom_iff,
        Set.nonempty_def, Set.mem_ofPred_eq, toBaire_toMultifunction_dom]
      refine ⟨fun ⟨_, hxg, _, _⟩ ↦ hxg, fun hxg ↦ ?_⟩
      obtain ⟨w, hw⟩ := (Multifunction.mem_dom_iff _).mp
        ((toBaire_toMultifunction_dom g).symm ▸ hxg)
      exact ⟨pairStream (fstStream px') w, hxg, fstStream_pairStream _ _, by simpa using hw⟩
    have hf₀_dom : ∀ pw : ℕ → ℕ, pw ∈ f₀.dom ↔
        ∃ u ∈ evalCont (fstStream pw) (sndStream pw), u ∈ f.realizerDom := fun pw ↦ by
      simp only [f₀, Problem.dom_eq, ofBaireMulti_toMultifunction, Multifunction.mem_dom_iff,
        Set.nonempty_def, Set.mem_ofPred_eq, toBaire_toMultifunction_dom]
      refine ⟨fun ⟨_, hex, _, _⟩ ↦ hex, fun ⟨u, hu, huf⟩ ↦ ?_⟩
      obtain ⟨y, hy⟩ := (Multifunction.mem_dom_iff _).mp
        ((toBaire_toMultifunction_dom f).symm ▸ huf)
      exact ⟨pairStream y (sndStream pw), ⟨u, hu, huf⟩, sndStream_pairStream _ _,
        u, hu, by simpa using hy⟩
    rw [hg₀_dom px]
    simp_rw [hf₀_dom]
    simp only [g₀, f₀, ofBaireMulti_toMultifunction, Multifunction.coe_mk, Set.mem_ofPred_eq,
      Problem.dom_eq, toBaire_toMultifunction_dom]
    refine ⟨fun ⟨hxg, hall, hyw_g, u, hu, hyw_f⟩ ↦
      ⟨hxg, fun pw ⟨_, hfst, hsnd⟩ ↦ by rw [hfst]; exact hall (sndStream pw) hsnd,
        pairStream (fstStream px) (sndStream yw),
        ⟨hxg, fstStream_pairStream _ _, by simpa using hyw_g⟩,
        ⟨u, by simpa using hu,
          by rw [← toBaire_toMultifunction_dom, Multifunction.mem_dom_iff]
             exact ⟨fstStream yw, by simpa using hyw_f⟩⟩,
        by simp, u, by simpa using hu, by simpa using hyw_f⟩,
      fun ⟨hxg, hall, pw, ⟨_, hfst, hsnd⟩, _, hyw_snd, u, hu, hyw_fst⟩ ↦ ?_⟩
    have hpw_eq : pw = pairStream (fstStream px) (sndStream yw) := by
      rw [← pairStream_fstStream_sndStream pw, hfst, hyw_snd]
    subst hpw_eq
    simp only [fstStream_pairStream, sndStream_pairStream] at hall hsnd hu hyw_fst
    refine ⟨hxg, fun q hq ↦ ?_, hsnd, u, hu, hyw_fst⟩
    have h := hall (pairStream (fstStream px) q)
      ⟨hxg, fstStream_pairStream _ _, by simpa using hq⟩
    simpa only [fstStream_pairStream, sndStream_pairStream] using h
  exact ⟨f₀, g₀, ofBaireMulti_ρX _, ofBaireMulti_ρY _, ofBaireMulti_ρX _, ofBaireMulti_ρY _,
    hf₀_red, hg₀_red, heq ▸ WeihrauchEquiv.refl _⟩

/-- Greatest-element characterization of `(compProd f g).degree` in the Weihrauch degrees:
$\mathrm{deg}(f * g) = \max_{\le_{\mathrm{W}}} \{ \mathrm{deg}(f_0 \circ g_0) \mid
f_0 \le_{\mathrm{W}} f,\; g_0 \le_{\mathrm{W}} g \}$. -/
theorem isGreatest_compProd_degree {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) :
    IsGreatest
      {d : WeihrauchDegree | ∃ f₀ g₀ : Problem (ℕ → ℕ) (ℕ → ℕ),
        g₀.ρY = f₀.ρX ∧ WeihrauchReducible f₀ f ∧ WeihrauchReducible g₀ g ∧
        d = (compProblem f₀ g₀).degree}
      (compProd f g).degree := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f₀, g₀, hf₀X, _, _, hg₀Y, hf₀, hg₀, heq⟩ :=
      exists_compProblem_weihrauchEquiv_compProd f g
    exact ⟨f₀, g₀, hg₀Y.trans hf₀X.symm, hf₀, hg₀, Problem.degree_eq_degree_iff.mpr heq⟩
  · rintro d ⟨f₀, g₀, hY, hf₀, hg₀, rfl⟩
    exact Problem.degree_le_degree_iff.mpr
      (weihrauchReducible_compProblem_compProd hY hf₀ hg₀)

/-- Baire-space greatest-element characterization of `(compProd f g).degree` over problems
equipped with `Representation.idBaire`. -/
theorem isGreatest_compProd_degree_baire {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) :
    IsGreatest
      {d : WeihrauchDegree | ∃ f₀ g₀ : Problem (ℕ → ℕ) (ℕ → ℕ),
        f₀.ρX = Representation.idBaire ∧ f₀.ρY = Representation.idBaire ∧
        g₀.ρX = Representation.idBaire ∧ g₀.ρY = Representation.idBaire ∧
        WeihrauchReducible f₀ f ∧ WeihrauchReducible g₀ g ∧
        d = (compProblem f₀ g₀).degree}
      (compProd f g).degree := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f₀, g₀, hf₀X, hf₀Y, hg₀X, hg₀Y, hf₀, hg₀, heq⟩ :=
      exists_compProblem_weihrauchEquiv_compProd f g
    exact ⟨f₀, g₀, hf₀X, hf₀Y, hg₀X, hg₀Y, hf₀, hg₀, Problem.degree_eq_degree_iff.mpr heq⟩
  · rintro d ⟨f₀, g₀, hf₀X, _, _, hg₀Y, hf₀, hg₀, rfl⟩
    exact Problem.degree_le_degree_iff.mpr
      (weihrauchReducible_compProblem_compProd (hg₀Y.trans hf₀X.symm) hf₀ hg₀)

/-- Monotonicity of `compProd` under computable Weihrauch reducibility. -/
theorem weihrauchReducible_compProd {X₁ Y₁ U₁ V₁ X₂ Y₂ U₂ V₂ : Type*}
    {f₁ : Problem X₁ Y₁} {g₁ : Problem U₁ V₁} {f₂ : Problem X₂ Y₂} {g₂ : Problem U₂ V₂}
    (hf : WeihrauchReducible f₁ f₂) (hg : WeihrauchReducible g₁ g₂) :
    WeihrauchReducible (compProd f₁ g₁) (compProd f₂ g₂) := by
  obtain ⟨f₀, g₀, hf₀X, _, _, hg₀Y, hf₀, hg₀, heq⟩ :=
    exists_compProblem_weihrauchEquiv_compProd f₁ g₁
  exact heq.1.trans
    (weihrauchReducible_compProblem_compProd (hg₀Y.trans hf₀X.symm) (hf₀.trans hf) (hg₀.trans hg))

/-- Congruence of `compProd` under computable Weihrauch equivalence. -/
theorem weihrauchEquiv_compProd {X₁ Y₁ U₁ V₁ X₂ Y₂ U₂ V₂ : Type*}
    {f₁ : Problem X₁ Y₁} {g₁ : Problem U₁ V₁} {f₂ : Problem X₂ Y₂} {g₂ : Problem U₂ V₂}
    (hf : WeihrauchEquiv f₁ f₂) (hg : WeihrauchEquiv g₁ g₂) :
    WeihrauchEquiv (compProd f₁ g₁) (compProd f₂ g₂) :=
  ⟨weihrauchReducible_compProd hf.1 hg.1, weihrauchReducible_compProd hf.2 hg.2⟩

/-- Right identity law for `compProd` with `Problem.idBaire`:
$f * \mathrm{id} \equiv_{\mathrm{W}} f$. -/
theorem weihrauchEquiv_compProd_idBaire_right {X Y : Type*} (f : Problem X Y) :
    WeihrauchEquiv (compProd f Problem.idBaire) f := by
  refine ⟨?_, ?_⟩
  · refine weihrauchReducible_toBaire_right.mp
      ((weihrauchReducible_baire_iff (compProd_ρX _ _) (compProd_ρY _ _) rfl rfl).mpr
        ⟨fun px ↦ evalCont (fstStream px) (sndStream px),
          fun px_y ↦ Part.some (pairStream (sndStream px_y) (sndStream (fstStream px_y))),
          isType2Computable_evalCont_pair,
          isType2Computable_some_pair isType2Computable_sndStream
            (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_fstStream),
          fun px hdom ↦ ?_⟩)
    rw [compProd_dom] at hdom
    obtain ⟨_, hall⟩ := hdom
    obtain ⟨u, hu, huf⟩ := hall (sndStream px) (by simp)
    refine ⟨u, hu, by rwa [Problem.dom_eq, toBaire_toMultifunction_dom], fun y hy ↦ ?_⟩
    refine ⟨pairStream y (sndStream px), by simp,
      mem_compProd_toMultifunction_iff.mpr ⟨by simp, hall, by simp, u, by simpa using hu,
        by simpa using hy⟩⟩
  · refine (weihrauchEquiv_toBaire f).1.trans ?_
    have hid : f.toBaire = compProblem f.toBaire Problem.idBaire :=
      (compProblem_idBaire_right (Problem.toBaire_ρX f)).symm
    rw [hid]
    exact weihrauchReducible_compProblem_compProd (Problem.toBaire_ρX f).symm
      (weihrauchEquiv_toBaire f).2 (WeihrauchReducible.refl Problem.idBaire)

/-- Left identity law for `compProd` with `Problem.idBaire`:
$\mathrm{id} * g \equiv_{\mathrm{W}} g$. -/
theorem weihrauchEquiv_compProd_idBaire_left {U V : Type*} (g : Problem U V) :
    WeihrauchEquiv (compProd Problem.idBaire g) g := by
  refine ⟨?_, ?_⟩
  · let K : (ℕ → ℕ) →. (ℕ → ℕ) := fun px_q ↦
      (evalCont (fstStream (fstStream px_q)) (sndStream px_q)).map fun u ↦
        pairStream u (sndStream px_q)
    have hcEv := isType2Computable_evalCont_of_some
      (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_fstStream)
      isType2Computable_sndStream
    have hcK : IsType2Computable K :=
      isType2Computable_pair_some_right hcEv isType2Computable_sndStream
    refine weihrauchReducible_toBaire_right.mp
      ((weihrauchReducible_baire_iff (compProd_ρX _ _) (compProd_ρY _ _) rfl rfl).mpr
        ⟨fun px ↦ Part.some (sndStream px), K, isType2Computable_sndStream, hcK,
          fun px hdom ↦ ?_⟩)
    rw [compProd_dom] at hdom
    obtain ⟨hxg, hall⟩ := hdom
    refine ⟨sndStream px, Part.mem_some _,
      by rwa [Problem.dom_eq, toBaire_toMultifunction_dom], fun q hq ↦ ?_⟩
    obtain ⟨u, hu, _⟩ := hall q hq
    refine ⟨pairStream u q, ?_,
      mem_compProd_toMultifunction_iff.mpr ⟨hxg, hall, by simpa using hq, u, by simpa using hu,
        by simp⟩⟩
    dsimp only [K]
    rw [fstStream_pairStream, sndStream_pairStream]
    exact (Part.mem_map_iff _).mpr ⟨u, hu, rfl⟩
  · refine (weihrauchEquiv_toBaire g).1.trans ?_
    have hid : g.toBaire = compProblem Problem.idBaire g.toBaire :=
      (compProblem_idBaire_left (Problem.toBaire_ρY g)).symm
    rw [hid]
    exact weihrauchReducible_compProblem_compProd (Problem.toBaire_ρY g)
      (WeihrauchReducible.refl Problem.idBaire) (weihrauchEquiv_toBaire g).2

/-- Whenever `Problem.idBaire ≤_W g`, every problem `f` reduces to `compProd f g`. -/
theorem weihrauchReducible_self_compProd_left {X Y U V : Type*}
    (f : Problem X Y) {g : Problem U V} (hg : WeihrauchReducible Problem.idBaire g) :
    WeihrauchReducible f (compProd f g) :=
  (weihrauchEquiv_compProd_idBaire_right f).2.trans
    (weihrauchReducible_compProd (WeihrauchReducible.refl f) hg)

/-- Whenever `Problem.idBaire ≤_W f`, every problem `g` reduces to `compProd f g`. -/
theorem weihrauchReducible_self_compProd_right {X Y U V : Type*}
    {f : Problem X Y} (g : Problem U V) (hf : WeihrauchReducible Problem.idBaire f) :
    WeihrauchReducible g (compProd f g) :=
  (weihrauchEquiv_compProd_idBaire_left g).2.trans
    (weihrauchReducible_compProd hf (WeihrauchReducible.refl g))

/-- Associativity of the compositional product: $(f * g) * h \equiv_{\mathrm{W}} f * (g * h)$. -/
theorem weihrauchEquiv_compProd_assoc {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type*}
    (f : Problem X₁ Y₁) (g : Problem X₂ Y₂) (h : Problem X₃ Y₃) :
    WeihrauchEquiv (compProd (compProd f g) h) (compProd f (compProd g h)) := by
  refine ⟨?_, ?_⟩
  · let G₁ : (ℕ → ℕ) →. (ℕ → ℕ) := fun pw ↦ (evalCont (fstStream pw) (sndStream pw)).map sndStream
    have hcG₁ : IsType2Computable G₁ :=
      isType2Computable_map_some isType2Computable_sndStream isType2Computable_evalCont_pair
    obtain ⟨γ₁, hcγ₁, hγ₁⟩ := exists_isType2Computable_evalCont_curry hcG₁
    let G₂ : (ℕ → ℕ) →. (ℕ → ℕ) := fun p_vw ↦
      ((evalCont (fstStream p_vw) (sndStream (sndStream p_vw))).map fun qy ↦
        pairStream qy (sndStream p_vw)).bind fun qy_vw ↦
          evalCont (fstStream (fstStream qy_vw)) (fstStream (sndStream qy_vw))
    have hcG₂_ev₁ := isType2Computable_evalCont_of_some isType2Computable_fstStream
      (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream)
    have hcG₂_mid := isType2Computable_pair_some_right hcG₂_ev₁ isType2Computable_sndStream
    have hcG₂_ev₂ := isType2Computable_evalCont_of_some
      (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_fstStream)
      (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_sndStream)
    have hcG₂ : IsType2Computable G₂ := hcG₂_ev₂.comp hcG₂_mid
    obtain ⟨γ₂, hcγ₂, hγ₂⟩ := exists_isType2Computable_evalCont_curry hcG₂
    let H₁ : (ℕ → ℕ) →. (ℕ → ℕ) := fun px ↦
      Part.some (pairStream (γ₂ (fstStream px)) (pairStream (γ₁ (fstStream px)) (sndStream px)))
    let K₁ : (ℕ → ℕ) →. (ℕ → ℕ) := fun _u ↦
      let u₁_vw := sndStream _u
      Part.some (pairStream (pairStream (fstStream u₁_vw) (fstStream (sndStream u₁_vw)))
        (sndStream (sndStream u₁_vw)))
    have hcH₁ : IsType2Computable H₁ :=
      isType2Computable_some_pair
        (isType2Computable_some_comp hcγ₂ isType2Computable_fstStream)
        (isType2Computable_some_pair
          (isType2Computable_some_comp hcγ₁ isType2Computable_fstStream)
          isType2Computable_sndStream)
    have hcK₁ : IsType2Computable K₁ :=
      isType2Computable_some_pair
        (isType2Computable_some_pair
          (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_sndStream)
          (isType2Computable_some_comp isType2Computable_fstStream
            (isType2Computable_some_comp isType2Computable_sndStream
              isType2Computable_sndStream)))
        (isType2Computable_some_comp isType2Computable_sndStream
          (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream))
    refine (weihrauchReducible_baire_iff (compProd_ρX _ _) (compProd_ρY _ _)
      (compProd_ρX _ _) (compProd_ρY _ _)).mpr ⟨H₁, K₁, hcH₁, hcK₁, fun px hdom ↦ ?_⟩
    rw [compProd_dom] at hdom
    obtain ⟨hxh, hall⟩ := hdom
    have hX_dom : pairStream (γ₁ (fstStream px)) (sndStream px) ∈ (compProd g h).dom := by
      rw [compProd_dom]
      refine ⟨by simpa using hxh, fun w hw ↦ ?_⟩
      simp only [sndStream_pairStream, fstStream_pairStream] at hw ⊢
      obtain ⟨qy, hqy_ev, hqy_dom⟩ := hall w hw
      have hqy_rdom : qy ∈ (compProd f g).dom := by
        simpa [Problem.dom_eq, compProd_toMultifunction_dom] using hqy_dom
      rw [compProd_dom] at hqy_rdom
      refine ⟨sndStream qy, ?_, hqy_rdom.1⟩
      rw [hγ₁]; exact (Part.mem_map_iff _).mpr ⟨qy, by simpa [G₁] using hqy_ev, rfl⟩
    have hPX_dom : pairStream (γ₂ (fstStream px))
        (pairStream (γ₁ (fstStream px)) (sndStream px)) ∈ (compProd f (compProd g h)).dom := by
      rw [compProd_dom]
      refine ⟨by simpa [← toBaire_toMultifunction_dom, ← Problem.dom_eq] using hX_dom,
        fun vw hvw ↦ ?_⟩
      simp only [sndStream_pairStream, fstStream_pairStream, toBaire_compProd,
        mem_compProd_toMultifunction_iff] at hvw ⊢
      obtain ⟨_, _, hw, y, hy_ev, hv⟩ := hvw
      obtain ⟨qy, hqy_ev, hqy_dom⟩ := hall (sndStream vw) hw
      have hqy_rdom : qy ∈ (compProd f g).dom := by
        simpa [Problem.dom_eq, compProd_toMultifunction_dom] using hqy_dom
      rw [compProd_dom] at hqy_rdom
      rw [hγ₁] at hy_ev
      obtain ⟨qy', hqy'_ev, hy_eq⟩ := (Part.mem_map_iff _).mp hy_ev
      simp only [fstStream_pairStream, sndStream_pairStream] at hqy'_ev
      have hqy_eq : qy' = qy := Part.mem_unique hqy'_ev hqy_ev
      subst hqy_eq hy_eq
      obtain ⟨z, hz_ev, hzf⟩ := hqy_rdom.2 (fstStream vw) hv
      refine ⟨z, ?_, hzf⟩
      rw [hγ₂]
      exact Part.mem_bind_iff.mpr ⟨pairStream qy' vw,
        (Part.mem_map_iff _).mpr ⟨qy', by simpa using hqy_ev,
          by rw [sndStream_pairStream]⟩,
        by simpa using hz_ev⟩
    refine ⟨_, Part.mem_some _, hPX_dom, fun u₁_vw hu₁_vw ↦ ?_⟩
    simp only [mem_compProd_toMultifunction_iff, toBaire_compProd, fstStream_pairStream,
      sndStream_pairStream] at hu₁_vw
    obtain ⟨_, _, ⟨_, _, hw, y, hy_ev, hv⟩, z, hz_ev, hu₁⟩ := hu₁_vw
    obtain ⟨qy, hqy_ev, _⟩ := hall (sndStream (sndStream u₁_vw)) hw
    rw [hγ₁] at hy_ev
    obtain ⟨qy', hqy'_ev, hy_eq⟩ := (Part.mem_map_iff _).mp hy_ev
    simp only [fstStream_pairStream, sndStream_pairStream] at hqy'_ev
    have hqy_eq : qy' = qy := Part.mem_unique hqy'_ev hqy_ev
    subst hqy_eq hy_eq
    rw [hγ₂] at hz_ev
    obtain ⟨qy_vw, hqy_vw, hz_ev'⟩ := Part.mem_bind_iff.mp hz_ev
    obtain ⟨qy'', hqy''_ev, rfl⟩ := (Part.mem_map_iff _).mp hqy_vw
    have hqy''_eq : qy'' = qy' := Part.mem_unique (by simpa using hqy''_ev) hqy_ev
    subst hqy''_eq
    simp only [fstStream_pairStream, sndStream_pairStream] at hz_ev'
    refine ⟨pairStream (pairStream (fstStream u₁_vw) (fstStream (sndStream u₁_vw)))
        (sndStream (sndStream u₁_vw)),
      ?_, mem_compProd_toMultifunction_iff.mpr
        ⟨hxh, hall, by simpa using hw, qy'', by simpa using hqy_ev, ?_⟩⟩
    · dsimp only [K₁]
      rw [sndStream_pairStream]
      exact Part.mem_some _
    · rw [toBaire_compProd, mem_compProd_toMultifunction_iff]
      have hdom := (hall _ hw).choose_spec.2
      have hqy_dom : qy'' ∈ (compProd f g).dom := by
        have hqeq := Part.mem_unique hqy_ev (hall _ hw).choose_spec.1
        rw [hqeq]
        simpa [Problem.dom_eq, compProd_toMultifunction_dom] using hdom
      rw [compProd_dom] at hqy_dom
      refine ⟨hqy_dom.1, hqy_dom.2, ?_, z, ?_, ?_⟩
      · simpa only [fstStream_pairStream, sndStream_pairStream] using hv
      · simpa only [fstStream_pairStream, sndStream_pairStream] using hz_ev'
      · simpa only [fstStream_pairStream, sndStream_pairStream] using hu₁
  · let G₃ : (ℕ → ℕ) →. (ℕ → ℕ) := fun pw_v ↦
      evalCont (fstStream (fstStream pw_v))
        (pairStream (sndStream pw_v) (sndStream (fstStream pw_v)))
    have hcG₃ : IsType2Computable G₃ :=
      isType2Computable_evalCont_of_some
        (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_fstStream)
        (isType2Computable_some_pair isType2Computable_sndStream
          (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_fstStream))
    obtain ⟨γ₃, hcγ₃, hγ₃⟩ := exists_isType2Computable_evalCont_curry hcG₃
    let G₄ : (ℕ → ℕ) →. (ℕ → ℕ) := fun Ppg_w ↦
      (evalCont (sndStream (fstStream Ppg_w)) (sndStream Ppg_w)).map fun y ↦
        pairStream (γ₃ (pairStream (fstStream (fstStream Ppg_w)) (sndStream Ppg_w))) y
    have hcG₄_ev := isType2Computable_evalCont_of_some
      (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_fstStream)
      isType2Computable_sndStream
    have hcG₄_code := isType2Computable_some_comp hcγ₃
      (isType2Computable_some_pair
        (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_fstStream)
        isType2Computable_sndStream)
    have hcG₄ : IsType2Computable G₄ := isType2Computable_pair_some_left hcG₄_code hcG₄_ev
    obtain ⟨γ₄, hcγ₄, hγ₄⟩ := exists_isType2Computable_evalCont_curry hcG₄
    let H₂ : (ℕ → ℕ) →. (ℕ → ℕ) := fun PX ↦
      Part.some (pairStream (γ₄ (pairStream (fstStream PX) (fstStream (sndStream PX))))
        (sndStream (sndStream PX)))
    let K₂ : (ℕ → ℕ) →. (ℕ → ℕ) := fun _u ↦
      let uv_w := sndStream _u
      Part.some (pairStream (fstStream (fstStream uv_w))
        (pairStream (sndStream (fstStream uv_w)) (sndStream uv_w)))
    have hcH₂ : IsType2Computable H₂ :=
      isType2Computable_some_pair
        (isType2Computable_some_comp hcγ₄
          (isType2Computable_some_pair isType2Computable_fstStream
            (isType2Computable_some_comp isType2Computable_fstStream
              isType2Computable_sndStream)))
        (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream)
    have hcK₂ : IsType2Computable K₂ :=
      isType2Computable_some_pair
        (isType2Computable_some_comp isType2Computable_fstStream
          (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_sndStream))
        (isType2Computable_some_pair
          (isType2Computable_some_comp isType2Computable_sndStream
            (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_sndStream))
          (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream))
    refine (weihrauchReducible_baire_iff (compProd_ρX _ _) (compProd_ρY _ _)
      (compProd_ρX _ _) (compProd_ρY _ _)).mpr ⟨H₂, K₂, hcH₂, hcK₂, fun PX hdom ↦ ?_⟩
    rw [compProd_dom] at hdom
    obtain ⟨hX_rdom, hall⟩ := hdom
    have hX_dom : sndStream PX ∈ (compProd g h).dom := by
      simpa [Problem.dom_eq, compProd_toMultifunction_dom] using hX_rdom
    rw [compProd_dom] at hX_dom
    obtain ⟨hxh, hall_g⟩ := hX_dom
    have hpx_dom : pairStream (γ₄ (pairStream (fstStream PX) (fstStream (sndStream PX))))
        (sndStream (sndStream PX)) ∈ (compProd (compProd f g) h).dom := by
      rw [compProd_dom]
      refine ⟨by simpa using hxh, fun w hw ↦ ?_⟩
      simp only [sndStream_pairStream, fstStream_pairStream] at hw ⊢
      obtain ⟨y, hy_ev, hyg⟩ := hall_g w hw
      let q := γ₃ (pairStream (fstStream PX) w)
      have hqy_ev : pairStream q y ∈ evalCont
          (γ₄ (pairStream (fstStream PX) (fstStream (sndStream PX)))) w := by
        rw [hγ₄]
        exact (Part.mem_map_iff _).mpr ⟨y, by simpa using hy_ev, by simp [q]⟩
      have hqy_dom : pairStream q y ∈ (compProd f g).dom := by
        rw [compProd_dom]
        refine ⟨by simpa using hyg, fun v hv ↦ ?_⟩
        simp only [sndStream_pairStream, fstStream_pairStream] at hv ⊢
        have hvw : pairStream v w ∈ (compProd g h).toBaire.toMultifunction (sndStream PX) := by
          rw [toBaire_compProd, mem_compProd_toMultifunction_iff]
          exact ⟨hxh, hall_g, by simpa using hw, y, by simpa using hy_ev, by simpa using hv⟩
        obtain ⟨z, hz_ev, hzf⟩ := hall (pairStream v w) hvw
        refine ⟨z, ?_, hzf⟩
        dsimp only [q]; rw [hγ₃]
        simpa [G₃] using hz_ev
      exact ⟨pairStream q y, hqy_ev,
        by rwa [← toBaire_toMultifunction_dom, toBaire_compProd, ← Problem.dom_eq]⟩
    refine ⟨_, Part.mem_some _, hpx_dom, fun uv_w huv_w ↦ ?_⟩
    simp only [mem_compProd_toMultifunction_iff, toBaire_compProd, fstStream_pairStream,
      sndStream_pairStream] at huv_w
    obtain ⟨_, _, hw, qy, hqy_ev, _, _, hv, z, hz_ev, hu⟩ := huv_w
    rw [hγ₄] at hqy_ev
    obtain ⟨y, hy_ev, rfl⟩ := (Part.mem_map_iff _).mp hqy_ev
    simp only [fstStream_pairStream, sndStream_pairStream] at hy_ev hv hz_ev
    rw [hγ₃] at hz_ev
    simp only [G₃, fstStream_pairStream, sndStream_pairStream] at hz_ev
    refine ⟨pairStream (fstStream (fstStream uv_w))
        (pairStream (sndStream (fstStream uv_w)) (sndStream uv_w)),
      by simp [K₂], mem_compProd_toMultifunction_iff.mpr ⟨hX_rdom, hall, ?_, z, ?_, ?_⟩⟩
    · rw [toBaire_compProd, mem_compProd_toMultifunction_iff]
      exact ⟨hxh, hall_g, by simpa using hw, y, by simpa using hy_ev, by simpa using hv⟩
    · simpa using hz_ev
    · simpa using hu

/-- $n$-fold compositional product $f^{[n]}$ of a computational problem $f$:
$f^{[0]} = \mathrm{id}_{\mathbb{N}^\mathbb{N}}$, $f^{[1]} = f^r$, and
$f^{[n+2]} = f * f^{[n+1]}$. -/
def compProdIter {X Y : Type*} (f : Problem X Y) : ℕ → Problem (ℕ → ℕ) (ℕ → ℕ)
  | 0 => Problem.idBaire
  | 1 => f.toBaire
  | n + 2 => compProd f (compProdIter f (n + 1))

/-- Zeroth iterated compositional product: $f^{[0]} = \mathrm{id}_{\mathbb{N}^\mathbb{N}}$. -/
@[simp, grind =] theorem compProdIter_zero {X Y : Type*} (f : Problem X Y) :
    compProdIter f 0 = Problem.idBaire := by
  unfold compProdIter; rfl

/-- First iterated compositional product: $f^{[1]} = f^r$. -/
@[simp, grind =] theorem compProdIter_one {X Y : Type*} (f : Problem X Y) :
    compProdIter f 1 = f.toBaire := by
  unfold compProdIter; rfl

/-- Definitional recursion step for `compProdIter` at `n + 2`. -/
theorem compProdIter_add_two {X Y : Type*} (f : Problem X Y) (n : ℕ) :
    compProdIter f (n + 2) = compProd f (compProdIter f (n + 1)) := by
  cases n <;> simp [compProdIter]

/-- Positive successor step for `compProdIter`: for $n \ge 1$, $f^{[n+1]} = f * f^{[n]}$. -/
theorem compProdIter_succ_of_pos {X Y : Type*} (f : Problem X Y) {n : ℕ} (hn : 1 ≤ n) :
    compProdIter f (n + 1) = compProd f (compProdIter f n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m]
  exact compProdIter_add_two f m

/-- Input representation of `compProdIter f n`. -/
@[simp, grind =] theorem compProdIter_ρX {X Y : Type*} (f : Problem X Y) (n : ℕ) :
    (compProdIter f n).ρX = Representation.idBaire := by
  rcases n with _ | _ | n
  · rw [compProdIter_zero, Problem.idBaire_ρX]
  · rw [compProdIter_one, Problem.toBaire_ρX]
  · rw [compProdIter_add_two, compProd_ρX]

/-- Output representation of `compProdIter f n`. -/
@[simp, grind =] theorem compProdIter_ρY {X Y : Type*} (f : Problem X Y) (n : ℕ) :
    (compProdIter f n).ρY = Representation.idBaire := by
  rcases n with _ | _ | n
  · rw [compProdIter_zero, Problem.idBaire_ρY]
  · rw [compProdIter_one, Problem.toBaire_ρY]
  · rw [compProdIter_add_two, compProd_ρY]

/-- Baire reflection fixes `compProdIter f n`. -/
@[simp, grind =] theorem toBaire_compProdIter {X Y : Type*} (f : Problem X Y) (n : ℕ) :
    (compProdIter f n).toBaire = compProdIter f n :=
  toBaire_eq_self (compProdIter_ρX f n) (compProdIter_ρY f n)

/-- Iterated compositional product preserves computable Weihrauch reducibility. -/
theorem weihrauchReducible_compProdIter {X Y U V : Type*} {f : Problem X Y} {g : Problem U V}
    (h : WeihrauchReducible f g) (n : ℕ) :
    WeihrauchReducible (compProdIter f n) (compProdIter g n) := by
  rcases n with _ | _ | n
  · exact WeihrauchReducible.refl _
  · exact weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr h)
  · induction n with
    | zero =>
      rw [compProdIter_add_two, compProdIter_add_two, compProdIter_one, compProdIter_one]
      exact weihrauchReducible_compProd h
        (weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr h))
    | succ n ih =>
      rw [compProdIter_add_two f (n + 1), compProdIter_add_two g (n + 1)]
      exact weihrauchReducible_compProd h ih

/-- Iterated compositional product preserves computable Weihrauch equivalence. -/
theorem weihrauchEquiv_compProdIter {X Y U V : Type*} {f : Problem X Y} {g : Problem U V}
    (h : WeihrauchEquiv f g) (n : ℕ) :
    WeihrauchEquiv (compProdIter f n) (compProdIter g n) :=
  ⟨weihrauchReducible_compProdIter h.1 n, weihrauchReducible_compProdIter h.2 n⟩

end CompositionalProduct

section BGMJumpProperties

private def idContCode (n : ℕ) : ℕ :=
  let wk := Denumerable.ofNat (List ℕ × ℕ) n
  (wk.1[wk.2]?.map (· + 1)).getD 0

private lemma computable_idContCode : Computable idContCode := by
  have hwk : Computable (Denumerable.ofNat (List ℕ × ℕ)) :=
    (Primrec.ofNat (List ℕ × ℕ)).to_comp
  have hget : Computable fun n : ℕ ↦
      let wk := Denumerable.ofNat (List ℕ × ℕ) n
      wk.1[wk.2]? :=
    Computable.list_getElem?.comp (Computable.fst.comp hwk) (Computable.snd.comp hwk)
  exact Computable.option_getD
    (Computable.option_map hget (Computable.succ.comp Computable.snd).to₂)
    (Computable.const 0)

private lemma contStep_idContCode (w : List ℕ) (k : ℕ) :
    contStep idContCode w k = w[k]? := by
  have hitem : ∀ t : ℕ,
      (let v := idContCode (Encodable.encode (w.take t, k))
       if v = 0 then none else some (v - 1)) = (w.take t)[k]? := by
    intro t
    dsimp only [idContCode]
    rw [Denumerable.ofNat_encode]
    cases (w.take t)[k]? <;> simp
  have hfm : ((List.range (w.length + 1)).filterMap fun t ↦
      let v := idContCode (Encodable.encode (w.take t, k))
      if v = 0 then none else some (v - 1)) =
      (List.range (w.length + 1)).filterMap fun t ↦ (w.take t)[k]? :=
    List.filterMap_congr fun t _ ↦ hitem t
  rw [contStep_def, hfm]
  cases hw : w[k]? with
  | none =>
    suffices ((List.range (w.length + 1)).filterMap fun t ↦ (w.take t)[k]?) = [] by
      simp [this]
    rw [List.filterMap_eq_nil_iff]
    intro t _
    cases ht : (w.take t)[k]? with
    | none => rfl
    | some b =>
      have hw' : w[k]? = some b := IsPrefixMonotone.id.getElem?_eq_some (List.take_prefix t w) ht
      rw [hw] at hw'
      cases hw'
  | some b =>
    have hmem : b ∈ (List.range (w.length + 1)).filterMap fun t ↦ (w.take t)[k]? := by
      refine List.mem_filterMap.mpr ⟨w.length, List.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
      simpa using hw
    have hex : ∃ b' : ℕ,
        ((List.range (w.length + 1)).filterMap fun t ↦ (w.take t)[k]?).head? = some b' := by
      cases hlist : (List.range (w.length + 1)).filterMap fun t ↦ (w.take t)[k]? with
      | nil => rw [hlist] at hmem; simp at hmem
      | cons a _ => exact ⟨a, rfl⟩
    obtain ⟨b', hb'⟩ := hex
    obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp (List.mem_of_head? hb')
    have hw' : w[k]? = some b' := IsPrefixMonotone.id.getElem?_eq_some (List.take_prefix t w) ht
    rw [hw] at hw'
    exact (Option.some.inj hw') ▸ hb'

private lemma evalCont_idContCode : evalCont idContCode = PFun.id (ℕ → ℕ) := by
  refine PFun.ext fun p q ↦ ?_
  rw [evalCont_def,
    (isPrefixConsistent_contStep idContCode).mem_evalWordMachine_wordMachineOfStep_iff,
    PFun.id_apply, Part.mem_some_iff]
  simp_rw [contStep_idContCode]
  refine ⟨fun hall ↦ funext fun k ↦ ?_, fun hq k ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hall k
    obtain ⟨hk, hval⟩ := List.getElem?_eq_some_iff.mp hn
    rw [getElem_prefixWord] at hval
    exact hval.symm
  · subst q
    refine ⟨k + 1, ?_⟩
    have hk : k < (prefixWord p (k + 1)).length := by simp
    rw [List.getElem?_eq_getElem hk, getElem_prefixWord]

/-- The Brattka–Gherardi–Marcone jump $f'$ strongly Weihrauch reduces to $f * \lim$. -/
theorem strongWeihrauchReducible_jump_compProd_lim {X Y : Type*} (f : Problem X Y) :
    StrongWeihrauchReducible f.jump (compProd f Problem.lim) := by
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ Part.some (pairStream idContCode p), fun yw ↦ Part.some (fstStream yw),
      isType2Computable_some_pair (IsType2Computable.const computable_idContCode)
        IsType2Computable.id,
      isType2Computable_fstStream, fun p x hxp hne ↦ ?_⟩
  rw [Problem.jump_ρX, ← Representation.isName_iff_mem, Representation.isName_jump_iff] at hxp
  obtain ⟨q, ht, hxq⟩ := hxp
  simp only [Problem.jump_toMultifunction] at hne
  obtain ⟨y₀, hy₀⟩ := hne
  have hq_dom : q ∈ f.realizerDom := ⟨x, hxq, ⟨y₀, hy₀⟩⟩
  have hp_lim : p ∈ Problem.lim.realizerDom := ⟨p, by simp, ⟨q, ht⟩⟩
  have hpx_dom : pairStream idContCode p ∈ (compProd f Problem.lim).dom := by
    rw [compProd_dom]
    refine ⟨by simpa using hp_lim, fun q' hq' ↦ ?_⟩
    simp only [sndStream_pairStream, toBaire_lim, Problem.lim_toMultifunction,
      mem_limMulti_iff] at hq'
    have hq_eq : q' = q := tendsto_nhds_unique hq' ht
    subst hq_eq
    refine ⟨q', ?_, hq_dom⟩
    rw [fstStream_pairStream, evalCont_idContCode, PFun.id_apply]
    exact Part.mem_some q'
  have hne_cp :
      ((compProd f Problem.lim).toMultifunction (pairStream idContCode p)).Nonempty := by
    rw [← Multifunction.mem_dom_iff, ← Problem.dom_eq]; exact hpx_dom
  refine ⟨pairStream idContCode p, Part.mem_some _, pairStream idContCode p, by simp, hne_cp,
    fun yw yw' hyw hyw_rel ↦ ?_⟩
  have hyw_eq : yw' = yw := by simpa using hyw
  subst yw'
  rw [mem_compProd_toMultifunction_iff] at hyw_rel
  simp only [sndStream_pairStream, fstStream_pairStream, toBaire_lim,
    Problem.lim_toMultifunction, mem_limMulti_iff] at hyw_rel
  obtain ⟨_, _, hq', u, hu_ev, huf⟩ := hyw_rel
  have hq_eq : sndStream yw = q := tendsto_nhds_unique hq' ht
  rw [hq_eq, evalCont_idContCode, PFun.id_apply, Part.mem_some_iff] at hu_ev
  subst hu_ev
  obtain ⟨x', hx'q, _, y, hyr, hyx'⟩ := huf
  have hx_eq : x' = x := Part.mem_unique hx'q hxq
  subst hx_eq
  exact ⟨fstStream yw, Part.mem_some _, y, by simpa using hyr, by simpa using hyx'⟩

/-- The Brattka–Gherardi–Marcone jump $f'$ Weihrauch reduces to $f * \lim$. -/
theorem weihrauchReducible_jump_compProd_lim {X Y : Type*} (f : Problem X Y) :
    WeihrauchReducible f.jump (compProd f Problem.lim) :=
  (strongWeihrauchReducible_jump_compProd_lim f).weihrauchReducible

/-- Constant-zero Baire-space function $c(p) = 0^{\mathbb{N}}$. -/
def constZeroProblem : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun _ ↦ {fun _ ↦ 0}⟩

/-- Definitional equality for `constZeroProblem`. -/
theorem constZeroProblem_def :
    constZeroProblem = ofBaireMulti ⟨fun _ ↦ {fun _ ↦ 0}⟩ := by rfl

/-- Input representation of `constZeroProblem`. -/
@[simp, grind =] theorem constZeroProblem_ρX :
    constZeroProblem.ρX = Representation.idBaire := by
  rw [constZeroProblem_def, ofBaireMulti_ρX]

/-- Output representation of `constZeroProblem`. -/
@[simp, grind =] theorem constZeroProblem_ρY :
    constZeroProblem.ρY = Representation.idBaire := by
  rw [constZeroProblem_def, ofBaireMulti_ρY]

/-- Underlying multi-function of `constZeroProblem`. -/
@[simp, grind =] theorem constZeroProblem_toMultifunction (p : ℕ → ℕ) :
    constZeroProblem.toMultifunction p = {fun _ ↦ 0} := by
  rw [constZeroProblem_def, ofBaireMulti_toMultifunction]

/-- Multi-function domain of `constZeroProblem`. -/
@[simp, grind =] theorem constZeroProblem_toMultifunction_dom :
    constZeroProblem.toMultifunction.dom = Set.univ := by
  ext p; simp

/-- Input domain of `constZeroProblem`. -/
@[grind =] theorem constZeroProblem_dom :
    constZeroProblem.dom = Set.univ := constZeroProblem_toMultifunction_dom

/-- Baire reflection fixes `constZeroProblem`. -/
@[simp, grind =] theorem toBaire_constZeroProblem :
    constZeroProblem.toBaire = constZeroProblem :=
  toBaire_eq_self constZeroProblem_ρX constZeroProblem_ρY

private theorem strongWeihrauchReducible_self_jump {X Y : Type*} (P : Problem X Y) :
    StrongWeihrauchReducible P P.jump := by
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ Part.some (tupleStream fun _ ↦ p), PFun.id (ℕ → ℕ),
      isType2Computable_diagTuple, IsType2Computable.id, fun p x hxp hne ↦ ?_⟩
  refine ⟨tupleStream fun _ ↦ p, Part.mem_some _, x, ?_, hne,
    fun r y hyr hyP ↦ ⟨r, Part.mem_some r, y, hyr, hyP⟩⟩
  rw [Problem.jump_ρX, ← Representation.isName_iff_mem, Representation.isName_jump_iff]
  refine ⟨p, ?_, hxp⟩
  rw [show unpairSeq (tupleStream fun _ ↦ p) = fun _ ↦ p from
    funext fun k ↦ unpairSeq_tupleStream (fun _ ↦ p) k]
  exact tendsto_const_nhds

/-- The constant-zero function satisfies $c' \equiv_{\mathrm{sW}} c$ under the BGM jump. -/
theorem strongWeihrauchEquiv_jump_constZeroProblem :
    StrongWeihrauchEquiv constZeroProblem.jump constZeroProblem := by
  refine ⟨?_, strongWeihrauchReducible_self_jump constZeroProblem⟩
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨fun _ ↦ Part.some (fun _ ↦ 0), fun _ ↦ Part.some (fun _ ↦ 0),
      IsType2Computable.const (Computable.const 0),
      IsType2Computable.const (Computable.const 0), fun p x _ _ ↦ ?_⟩
  exact ⟨fun _ ↦ 0, Part.mem_some _, fun _ ↦ 0, by simp, ⟨fun _ ↦ 0, by simp⟩,
    fun _ _ _ _ ↦ ⟨fun _ ↦ 0, Part.mem_some _, fun _ ↦ 0, by simp, by simp⟩⟩

/-- The constant-zero function satisfies $c' \equiv_{\mathrm{W}} c$ under the BGM jump (the BGM
jump is not strictly increasing on Weihrauch degrees). -/
theorem weihrauchEquiv_jump_constZeroProblem :
    WeihrauchEquiv constZeroProblem.jump constZeroProblem :=
  strongWeihrauchEquiv_jump_constZeroProblem.weihrauchEquiv

/-- The BGM jump of `Problem.idBaire` is strongly Weihrauch equivalent to `Problem.lim`:
$\mathrm{id}_{\mathbb{N}^\mathbb{N}}' \equiv_{\mathrm{sW}} \lim$. -/
theorem strongWeihrauchEquiv_jump_idBaire_lim :
    StrongWeihrauchEquiv Problem.idBaire.jump Problem.lim := by
  refine ⟨strongWeihrauchReducible_iff_pointwise.mpr
      ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
        fun p x hxp _ ↦ ?_⟩,
    strongWeihrauchReducible_iff_pointwise.mpr
      ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
        fun p u hup hne ↦ ?_⟩⟩
  · rw [Problem.jump_ρX, ← Representation.isName_iff_mem, Representation.isName_jump_iff] at hxp
    obtain ⟨q, ht, hqx⟩ := hxp
    have hq_eq : q = x := by simpa using hqx
    subst hq_eq
    refine ⟨p, Part.mem_some p, p, by simp, ⟨q, by simpa using ht⟩, fun r v hvr hvp ↦ ?_⟩
    have hv_eq : v = r := by simpa using hvr
    subst hv_eq
    have hv_lim : Filter.Tendsto (unpairSeq p) Filter.atTop (nhds v) := by simpa using hvp
    have hvq : v = q := tendsto_nhds_unique hv_lim ht
    subst hvq
    exact ⟨v, Part.mem_some v, v, by simp, by simp⟩
  · have hu_eq : u = p := by simpa using hup
    subst hu_eq
    obtain ⟨x, hx⟩ := hne
    have ht : Filter.Tendsto (unpairSeq u) Filter.atTop (nhds x) := by simpa using hx
    refine ⟨u, Part.mem_some u, x, ?_, ⟨x, by simp⟩, fun r v hvr hvx ↦ ?_⟩
    · rw [Problem.jump_ρX, ← Representation.isName_iff_mem, Representation.isName_jump_iff]
      exact ⟨x, ht, by simp⟩
    · have hv_eq : v = r := by simpa using hvr
      have hv_eq' : v = x := by simpa using hvx
      subst hv_eq hv_eq'
      exact ⟨v, Part.mem_some v, v, by simp, by simpa using ht⟩

/-- The BGM jump of `Problem.idBaire` is Weihrauch equivalent to `Problem.lim`:
$\mathrm{id}_{\mathbb{N}^\mathbb{N}}' \equiv_{\mathrm{W}} \lim$. -/
theorem weihrauchEquiv_jump_idBaire_lim :
    WeihrauchEquiv Problem.idBaire.jump Problem.lim :=
  strongWeihrauchEquiv_jump_idBaire_lim.weihrauchEquiv

/-- The constant-zero function is Weihrauch equivalent to `Problem.idBaire`:
$c \equiv_{\mathrm{W}} \mathrm{id}_{\mathbb{N}^\mathbb{N}}$. -/
theorem weihrauchEquiv_constZeroProblem_idBaire :
    WeihrauchEquiv constZeroProblem Problem.idBaire := by
  refine ⟨?_, ?_⟩
  · exact (strongWeihrauchReducible_iff_pointwise.mpr
      ⟨fun _ ↦ Part.some (fun _ ↦ 0), fun _ ↦ Part.some (fun _ ↦ 0),
        IsType2Computable.const (Computable.const 0),
        IsType2Computable.const (Computable.const 0), fun _ _ _ _ ↦
        ⟨fun _ ↦ 0, Part.mem_some _, fun _ ↦ 0, by simp, ⟨fun _ ↦ 0, by simp⟩,
          fun _ _ _ _ ↦ ⟨fun _ ↦ 0, Part.mem_some _, fun _ ↦ 0, by simp, by simp⟩⟩⟩
      ).weihrauchReducible
  · exact weihrauchReducible_idBaire_of_realizerDom_eq_univ
      (by rw [constZeroProblem_def, ofBaireMulti_realizerDom]; ext p; simp)

private lemma not_weihrauchReducible_lim_idBaire :
    ¬ WeihrauchReducible Problem.lim Problem.idBaire := by
  intro hred
  have hs : StrongWeihrauchReducible Problem.lim Problem.idBaire :=
    (isCylinder_idBaire.weihrauchReducible_iff_strongWeihrauchReducible Problem.lim).mp hred
  obtain ⟨H, K, hcH, hcK, hpt⟩ := strongWeihrauchReducible_iff_pointwise.mp hs
  classical
  have hcomp : IsType2Continuous (fun p ↦ (H p).bind K) :=
    hcK.isType2Continuous.comp hcH.isType2Continuous
  have hdom : ∀ p ∈ limMulti.realizerDom Representation.idBaire,
      ((H p).bind K).Dom := fun p ⟨x, hxp, q, hqx⟩ ↦ by
    have hx_eq : p = x := by simpa using hxp
    subst x
    obtain ⟨u', hu', u, hup, -, hKpt⟩ := hpt (by simp : p ∈ Problem.lim.ρX p) ⟨q, hqx⟩
    have hu_eq : u = u' := by simpa using hup
    subst u
    obtain ⟨r, hr, -⟩ := hKpt (by simp : u' ∈ Problem.idBaire.ρY u') (by simp)
    exact Part.dom_iff_mem.mpr ⟨r, Part.mem_bind_iff.mpr ⟨u', hu', hr⟩⟩
  have hreal : limMulti.IsContinuouslyRealizable
      Representation.idBaire Representation.idBaire := by
    refine (Multifunction.isContinuouslyRealizable_iff _ _ _).mpr
      ⟨fun p ↦ if hp : p ∈ limMulti.realizerDom Representation.idBaire
          then ((H p).bind K).get (hdom p hp) else fun _ ↦ 0,
        ⟨?_, ?_⟩⟩
    · refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have hres : (limMulti.realizerDom Representation.idBaire).domRestrict
            (fun p ↦ if hp : p ∈ limMulti.realizerDom Representation.idBaire
              then ((H p).bind K).get (hdom p hp) else fun _ ↦ 0) =
          fun p : limMulti.realizerDom Representation.idBaire ↦
            ((H p.1).bind K).get (hdom p.1 p.2) :=
        funext fun p ↦ by dsimp [Set.domRestrict]; exact dite_eq_left p.2
      rw [hres]
      exact hcomp.continuous_dom.comp (continuous_subtype_val.subtype_mk fun p ↦ hdom p.1 p.2)
    · refine (Multifunction.isRealizer_iff _ _ _ _).mpr fun p x hxp hx_dom ↦ ?_
      have hx_eq : p = x := by simpa using hxp
      subst x
      have hp_rdom : p ∈ limMulti.realizerDom Representation.idBaire := ⟨p, by simp, hx_dom⟩
      obtain ⟨q₀, hq₀⟩ := hx_dom
      obtain ⟨u', hu', u, hup, -, hKpt⟩ := hpt (by simp : p ∈ Problem.lim.ρX p) ⟨q₀, hq₀⟩
      have hu_eq : u = u' := by simpa using hup
      subst u
      obtain ⟨r, hr, y, hyr, hyx⟩ := hKpt (by simp : u' ∈ Problem.idBaire.ρY u') (by simp)
      have hget : ((H p).bind K).get (hdom p hp_rdom) = r :=
        Part.mem_unique (Part.get_mem (hdom p hp_rdom)) (Part.mem_bind_iff.mpr ⟨u', hu', hr⟩)
      have hy_eq : y = r := by simpa using hyr
      subst hy_eq
      refine ⟨y, by simpa using hyx, ?_⟩
      rw [dite_eq_left hp_rdom, hget]
      simp
  exact Problem.not_isContinuouslyRealizable_limMulti hreal

/-- Failure of weak monotonicity of the BGM jump on Weihrauch degrees: $c \equiv_{\mathrm{W}}
\mathrm{id}$ yet $\mathrm{id}' \not\le_{\mathrm{W}} c'$. -/
theorem not_weihrauchReducible_jump_idBaire_jump_constZeroProblem :
    ¬ WeihrauchReducible Problem.idBaire.jump constZeroProblem.jump := by
  intro h
  exact not_weihrauchReducible_lim_idBaire
    (weihrauchEquiv_jump_idBaire_lim.2.trans
      (h.trans (weihrauchEquiv_jump_constZeroProblem.1.trans
        weihrauchEquiv_constZeroProblem_idBaire.1)))

/-- The converse to $f' \le_{\mathrm{W}} f * \lim$ fails in general, witnessed by
$f = \mathrm{constZeroProblem}$. -/
theorem exists_not_weihrauchReducible_compProd_lim_jump :
    ∃ f : Problem (ℕ → ℕ) (ℕ → ℕ), ¬ WeihrauchReducible (compProd f Problem.lim) f.jump := by
  refine ⟨constZeroProblem, fun h ↦ not_weihrauchReducible_lim_idBaire ?_⟩
  exact (weihrauchReducible_self_compProd_right Problem.lim
    weihrauchEquiv_constZeroProblem_idBaire.2).trans
    (h.trans (weihrauchEquiv_jump_constZeroProblem.1.trans
      weihrauchEquiv_constZeroProblem_idBaire.1))

/-- Weak monotonicity of the BGM jump on computable strong Weihrauch reducibility:
if $f \le_{\mathrm{sW}} g$, then $f' \le_{\mathrm{sW}} g'$. -/
theorem strongWeihrauchReducible_jump_of_strongWeihrauchReducible
    {X Y U V : Type*} {f : Problem X Y} {g : Problem U V}
    (h : StrongWeihrauchReducible f g) :
    StrongWeihrauchReducible f.jump g.jump := by
  obtain ⟨H, K, hcH, hcK, hpt⟩ := strongWeihrauchReducible_iff_pointwise.mp h
  obtain ⟨φ, hcφ, hφ_mono, rfl⟩ := isType2Computable_iff.mp hcH
  let bound : ℕ → ℕ := fun idx ↦ Nat.pair idx.unpair.1 idx.unpair.1 + 1
  let stepWord : List ℕ → ℕ → List ℕ := fun W n ↦
    (List.range n).map fun j ↦ W.getD (Nat.pair n j) 0
  let outFn : List ℕ → ℕ → ℕ := fun W idx ↦
    (φ (stepWord W idx.unpair.1)).getD idx.unpair.2 0
  let H' : (ℕ → ℕ) → ℕ → ℕ := fun P idx ↦ outFn (prefixWord P (bound idx)) idx
  have hbound : Computable bound :=
    (Primrec.succ.comp (Primrec₂.natPair.comp
      (Primrec.fst.comp Primrec.unpair) (Primrec.fst.comp Primrec.unpair))).to_comp
  have hstepWord : Primrec₂ stepWord :=
    (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂
  have houtFn : Computable₂ outFn := by
    have hget : Computable fun Widx : List ℕ × ℕ ↦
        (φ (stepWord Widx.1 Widx.2.unpair.1))[Widx.2.unpair.2]? :=
      Computable.list_getElem?.comp
        (hcφ.comp (hstepWord.to_comp.comp Computable.fst
          (Computable.fst.comp (Computable.unpair.comp Computable.snd))))
        (Computable.snd.comp (Computable.unpair.comp Computable.snd))
    exact (Computable.option_getD hget (Computable.const 0)).to₂.of_eq fun p ↦ by
      simp [outFn, List.getD_eq_getElem?_getD]
  have hcH' : IsType2Computable (fun P ↦ Part.some (H' P)) :=
    isType2Computable_of_bounded_prefix hbound houtFn
  have hstep_eq : ∀ (P : ℕ → ℕ) (n k : ℕ),
      unpairSeq (H' P) n k = (φ (prefixWord (unpairSeq P n) n)).getD k 0 := by
    intro P n k
    rw [unpairSeq_apply]
    dsimp only [H', outFn, stepWord, bound]
    rw [Nat.unpair_pair]
    congr 2
    refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
    simp only [List.length_map, List.length_range] at hj₁
    have hlt : Nat.pair n j < Nat.pair n n + 1 := by
      by_cases hnj : n < j <;> simp only [Nat.pair, hnj, ↓reduceIte, lt_irrefl] <;> omega
    simp only [List.getElem_map, List.getElem_range, getElem_prefixWord]
    rw [unpairSeq_apply]
    exact getD_prefixWord P hlt 0
  refine strongWeihrauchReducible_iff_pointwise.mpr ⟨fun P ↦ Part.some (H' P), K, hcH', hcK,
    fun P x hxP hne ↦ ?_⟩
  rw [Problem.jump_ρX, ← Representation.isName_iff_mem, Representation.isName_jump_iff] at hxP
  obtain ⟨p, hPt, hxp⟩ := hxP
  simp only [Problem.jump_toMultifunction] at hne
  obtain ⟨hp, hhp, z, hzp, hnez, hKpt⟩ := hpt hxp hne
  have hlim : Filter.Tendsto (unpairSeq (H' P)) Filter.atTop (nhds hp) := by
    rw [tendsto_pi_nhds]
    intro k
    rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]
    obtain ⟨m, hm⟩ := hφ_mono.mem_evalWordMachine_iff_exists_getElem?.mp hhp k
    have hcoord : ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N, unpairSeq P n j = p j := fun j ↦ by
      have hj := tendsto_pi_nhds.mp hPt j
      rwa [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop] at hj
    choose N₀ hN₀ using hcoord
    let N : ℕ := ((List.range m).map N₀).foldr max m
    have hm_le_N : m ≤ N := by
      have hfold : ∀ (xs : List ℕ) (b : ℕ), b ≤ xs.foldr max b := fun xs b ↦ by
        induction xs with
        | nil => exact le_rfl
        | cons _ _ ih => exact ih.trans (le_max_right _ _)
      exact hfold _ _
    have hN₀_le : ∀ j < m, N₀ j ≤ N := fun j hj ↦ by
      have hmem : N₀ j ∈ (List.range m).map N₀ :=
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      have hfold : ∀ (xs : List ℕ) (a b : ℕ), a ∈ xs → a ≤ xs.foldr max b := by
        intro xs a b ha
        induction xs with
        | nil => simp at ha
        | cons y ys ih =>
          rcases List.mem_cons.mp ha with rfl | hys
          · exact le_max_left _ _
          · exact (ih hys).trans (le_max_right _ _)
      exact hfold _ _ _ hmem
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpfx_eq : prefixWord (unpairSeq P n) m = prefixWord p m := by
      refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
      simp only [length_prefixWord] at hj₁
      simp only [getElem_prefixWord]
      exact hN₀ j n ((hN₀_le j hj₁).trans hn)
    have hpre : prefixWord p m <+: prefixWord (unpairSeq P n) n := by
      rw [← hpfx_eq]
      exact prefixWord_isPrefix_iff.mpr (hm_le_N.trans hn)
    have hk_some : (φ (prefixWord (unpairSeq P n) n))[k]? = some (hp k) :=
      hφ_mono.getElem?_eq_some hpre hm
    rw [hstep_eq, List.getD_eq_getElem?_getD, hk_some, Option.getD_some]
  refine ⟨H' P, Part.mem_some _, z, ?_, by simpa using hnez, fun r w hwr hwz ↦ ?_⟩
  · rw [Problem.jump_ρX, ← Representation.isName_iff_mem, Representation.isName_jump_iff]
    exact ⟨hp, hlim, hzp⟩
  · obtain ⟨q, hqK, y, hyq, hyx⟩ := hKpt (by simpa using hwr) (by simpa using hwz)
    exact ⟨q, hqK, y, by simpa using hyq, by simpa using hyx⟩

/-- Congruence of `Problem.jump` under computable strong Weihrauch equivalence. -/
theorem strongWeihrauchEquiv_jump_of_strongWeihrauchEquiv
    {X Y U V : Type*} {f : Problem X Y} {g : Problem U V}
    (h : StrongWeihrauchEquiv f g) :
    StrongWeihrauchEquiv f.jump g.jump :=
  ⟨strongWeihrauchReducible_jump_of_strongWeihrauchReducible h.1,
    strongWeihrauchReducible_jump_of_strongWeihrauchReducible h.2⟩

end BGMJumpProperties

end Papers.arxiv_2402_13163
