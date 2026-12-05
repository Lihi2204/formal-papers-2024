module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Jasper Nalbach, Pierre
   Mathonet, Naïm Zénaïdi, Christopher W. Brown, Erika Ábrahám, James H. Davenport, Matthew
   England, "On Projective Delineability", arXiv:2411.13300 (v1),
   https://arxiv.org/abs/2411.13300v1, DOI: https://doi.org/10.1109/SYNASC65383.2024.00015.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13300.MultivariateOrder
public import TauCeti.Geometry.RealAlgebraic.Stack.Delineation

/-!
# Delineability and Projective Delineability

Formalization of Section 2 (`def:del`) and Section 4 (`proj-del.tex`) of Michel et al.,
*On Projective Delineability* (`arXiv:2411.13300v1`): real and projective zero loci, classical
and projective delineability (bridged from `TauCeti.Delineation`), Condition \eqref{eqn:etoile}
and Remark `rem:etoile`, Proposition `prop:linkDelProjdel`, Corollary `cor:linkDelProjdel`,
Example `ex:cub-hyp1`, and all four Section 4 counterexamples.

## Main declarations

- `Papers.arxiv_2411_13300.graphOn`, `Papers.arxiv_2411_13300.zeroSetReal`,
  `Papers.arxiv_2411_13300.zeroSetProjDeg`, `Papers.arxiv_2411_13300.zeroSetProj`.
- `Papers.arxiv_2411_13300.IsDelineable`,
  `Papers.arxiv_2411_13300.isDelineable_of_tauCetiDelineation`,
  `Papers.arxiv_2411_13300.IsProjDelineable`,
  `Papers.arxiv_2411_13300.IsProjDelineableOrderInvariant`.
- `Papers.arxiv_2411_13300.HasConstInftyMult`, `Papers.arxiv_2411_13300.remark_etoile`,
  `Papers.arxiv_2411_13300.isProjDelineable_iff_isDelineable_of_hasConstInftyMult`,
  `Papers.arxiv_2411_13300.isProjDelineable_iff_isDelineable_of_leadingCoeff_ne_zero`,
  `Papers.arxiv_2411_13300.isDelineable_of_isProjDelineable_of_leadingCoeff_eq_zero`.
- `Papers.arxiv_2411_13300.example_cub_hyp1`,
  `Papers.arxiv_2411_13300.counterexample_del_not_projdel`,
  `Papers.arxiv_2411_13300.counterexample_projdel_not_del`,
  `Papers.arxiv_2411_13300.counterexample_sign_invariant_lc`,
  `Papers.arxiv_2411_13300.counterexample_cor_disconnected`.

## Source correspondence

- `intro.tex`, Section 2 (lines 19–27): `IsDelineable`.
- `proj-del.tex`, Section 4 (lines 6–85): zero loci,
  `IsProjDelineable`, `HasConstInftyMult`, `remark_etoile`, `prop:linkDelProjdel`,
  `cor:linkDelProjdel`, `ex:cub-hyp1`, and Section 4 counterexamples.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial Projectivization Set Topology
open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2411_13300

@[simp] lemma evalAt_neg {m : ℕ} (x : Fin m → ℝ) (P : PolyMv m) :
    evalAt x (-P) = -evalAt x P := by simp [evalAt_def]

@[simp] lemma evalAt_sub {m : ℕ} (x : Fin m → ℝ) (P Q : PolyMv m) :
    evalAt x (P - Q) = evalAt x P - evalAt x Q := by simp [evalAt_def]

/-! ### Graphs and Zero Loci (`proj-del.tex`, lines 6–15) -/

/-- The graph $\mathrm{Graph}(f) \subseteq \alpha \times \beta$ of $f : S \to \beta$. -/
def graphOn {α β : Type*} (S : Set α) (f : S → β) : Set (α × β) :=
  {z | ∃ hx : z.1 ∈ S, z.2 = f ⟨z.1, hx⟩}

lemma mem_graphOn_iff {α β : Type*} {S : Set α} {f : S → β} {z : α × β} :
    z ∈ graphOn S f ↔ ∃ hx : z.1 ∈ S, z.2 = f ⟨z.1, hx⟩ := Iff.rfl

lemma graphOn_disjoint_iff {α β : Type*} {S : Set α} {f g : S → β} :
    Disjoint (graphOn S f) (graphOn S g) ↔ ∀ x : S, f x ≠ g x := by
  refine ⟨fun h x hfg ↦ ?_, fun h ↦ Set.disjoint_left.2 fun z ⟨hx, hf⟩ ⟨_, hg⟩ ↦
    h ⟨z.1, hx⟩ (hf.symm.trans hg)⟩
  exact Set.disjoint_left.1 h (show (x.1, f x) ∈ graphOn S f from ⟨x.2, rfl⟩) ⟨x.2, hfg⟩

lemma image_prodMap_id_graphOn {α β γ : Type*} (S : Set α) (f : S → β) (g : β → γ) :
    Prod.map id g '' graphOn S f = graphOn S (g ∘ f) := by
  ext ⟨x, y⟩
  refine ⟨fun ⟨⟨x', b⟩, ⟨hx', hb⟩, hEq⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦
    ⟨(x, f ⟨x, hx⟩), ⟨hx, rfl⟩, Prod.ext rfl hy.symm⟩⟩
  simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  exact ⟨hx', congrArg g hb⟩

/-- Real zero locus $Z_{\mathbb{R}}(P, S) = \{(\mathbf{x}, u) \in S \times \mathbb{R} \mid
P(\mathbf{x}, u) = 0\}$ (`proj-del.tex`, Section 4). -/
def zeroSetReal {m : ℕ} (P : PolyMv m) (S : Set (Fin m → ℝ)) : Set ((Fin m → ℝ) × ℝ) :=
  {z | z.1 ∈ S ∧ (evalAt z.1 P).IsRoot z.2}

/-- Fixed-degree projective zero locus $Z_{\mathbb{RP}^1}^d(P, S)$ of $P$ over $S$. -/
noncomputable def zeroSetProjDeg {m : ℕ} (d : ℕ) (P : PolyMv m) (S : Set (Fin m → ℝ)) :
    Set ((Fin m → ℝ) × RP1) :=
  {z | z.1 ∈ S ∧ IsProjRootPoly d (evalAt z.1 P) z.2}

/-- Projective zero locus $Z_{\mathbb{RP}^1}(P, S) = Z_{\mathbb{RP}^1}^{\deg_{x_n}(P)}(P, S)$
(`proj-del.tex`, Section 4). -/
noncomputable def zeroSetProj {m : ℕ} (P : PolyMv m) (S : Set (Fin m → ℝ)) :
    Set ((Fin m → ℝ) × RP1) :=
  zeroSetProjDeg P.natDegree P S

lemma mem_zeroSetReal_iff {m : ℕ} {P : PolyMv m} {S : Set (Fin m → ℝ)} {z : (Fin m → ℝ) × ℝ} :
    z ∈ zeroSetReal P S ↔ z.1 ∈ S ∧ (evalAt z.1 P).IsRoot z.2 := Iff.rfl

lemma mem_zeroSetProjDeg_iff {m d : ℕ} {P : PolyMv m} {S : Set (Fin m → ℝ)}
    {z : (Fin m → ℝ) × RP1} :
    z ∈ zeroSetProjDeg d P S ↔ z.1 ∈ S ∧ IsProjRootPoly d (evalAt z.1 P) z.2 := Iff.rfl

lemma mem_zeroSetProj_iff {m : ℕ} {P : PolyMv m} {S : Set (Fin m → ℝ)}
    {z : (Fin m → ℝ) × RP1} :
    z ∈ zeroSetProj P S ↔ z.1 ∈ S ∧ IsProjRootPoly P.natDegree (evalAt z.1 P) z.2 := Iff.rfl

@[simp] lemma zeroSetReal_empty {m : ℕ} (P : PolyMv m) : zeroSetReal P ∅ = ∅ := by
  ext z; simp [zeroSetReal]

@[simp] lemma zeroSetProjDeg_empty {m d : ℕ} (P : PolyMv m) : zeroSetProjDeg d P ∅ = ∅ := by
  ext z; simp [zeroSetProjDeg]

@[simp] lemma zeroSetProj_empty {m : ℕ} (P : PolyMv m) : zeroSetProj P ∅ = ∅ :=
  zeroSetProjDeg_empty P

lemma liftPhi_mem_zeroSetProjDeg_iff {m d : ℕ} {P : PolyMv m} (hP : P.natDegree ≤ d)
    {S : Set (Fin m → ℝ)} {z : (Fin m → ℝ) × ℝ} :
    liftPhi m z ∈ zeroSetProjDeg d P S ↔ z ∈ zeroSetReal P S := by
  rcases z with ⟨x, u⟩
  rw [liftPhi_apply, mem_zeroSetProjDeg_iff, mem_zeroSetReal_iff,
    isProjRootPoly_phi_iff ((natDegree_evalAt_le x P).trans hP)]

lemma phi_mem_zeroSetProj_iff {m : ℕ} {P : PolyMv m} {S : Set (Fin m → ℝ)}
    {x : Fin m → ℝ} {u : ℝ} :
    (x, phi u) ∈ zeroSetProj P S ↔ (x, u) ∈ zeroSetReal P S :=
  liftPhi_mem_zeroSetProjDeg_iff le_rfl (z := (x, u))

lemma infty_mem_zeroSetProjDeg_iff {m d : ℕ} {P : PolyMv m} (hP : P.natDegree ≤ d)
    {S : Set (Fin m → ℝ)} {x : Fin m → ℝ} :
    (x, infty) ∈ zeroSetProjDeg d P S ↔ x ∈ S ∧ MvPolynomial.eval x (P.coeff d) = 0 := by
  rw [mem_zeroSetProjDeg_iff, isProjRootPoly_infty_iff ((natDegree_evalAt_le x P).trans hP),
    coeff_evalAt]

lemma infty_mem_zeroSetProj_iff {m : ℕ} {P : PolyMv m} {S : Set (Fin m → ℝ)} {x : Fin m → ℝ} :
    (x, infty) ∈ zeroSetProj P S ↔ x ∈ S ∧ MvPolynomial.eval x (P.coeff P.natDegree) = 0 :=
  infty_mem_zeroSetProjDeg_iff le_rfl

lemma liftPhi_image_zeroSetReal_subset_zeroSetProj {m : ℕ} (P : PolyMv m) (S : Set (Fin m → ℝ)) :
    liftPhi m '' zeroSetReal P S ⊆ zeroSetProj P S := by
  rintro _ ⟨⟨x, u⟩, hz, rfl⟩; exact phi_mem_zeroSetProj_iff.2 hz

lemma liftPhi_image_zeroSetReal_eq_zeroSetProj_of_no_infty {m : ℕ} {P : PolyMv m}
    {S : Set (Fin m → ℝ)} (hlc : ∀ x ∈ S, MvPolynomial.eval x (P.coeff P.natDegree) ≠ 0) :
    liftPhi m '' zeroSetReal P S = zeroSetProj P S := by
  refine subset_antisymm (liftPhi_image_zeroSetReal_subset_zeroSetProj P S) ?_
  rintro ⟨x, p⟩ hxp
  have hp : p ≠ infty := fun hinf ↦ hlc x hxp.1 (infty_mem_zeroSetProj_iff.1 (hinf ▸ hxp)).2
  exact ⟨(x, phiInv ⟨p, hp⟩), phi_mem_zeroSetProj_iff.1 (by simpa using hxp), by simp⟩

/-! ### Classical and Projective Delineability (`def:del`, `def:projdel`) -/

/-- Definition `def:del` (`intro.tex`, Section 2): $P \in \mathbb{R}[\mathbf{x}; x_n]$ is
*delineable* on $S \subseteq \mathbb{R}^m$ if $Z_{\mathbb{R}}(P, S)$ is a finite disjoint union
of graphs of continuous real root functions with constant positive multiplicities. -/
def IsDelineable {m : ℕ} (P : PolyMv m) (S : Set (Fin m → ℝ)) : Prop :=
  ∃ (k : ℕ) (θ : Fin k → S → ℝ) (mult : Fin k → ℕ),
    (∀ i, Continuous (θ i)) ∧
    Pairwise (fun i j ↦ ∀ x : S, θ i x ≠ θ j x) ∧
    zeroSetReal P S = ⋃ i : Fin k, graphOn S (θ i) ∧
    ∀ i, 0 < mult i ∧ ∀ x : S, (evalAt x.1 P).rootMultiplicity (θ i x) = mult i

/-- Definition `def:projdel` (`proj-del.tex`, Section 4): $P \in \mathbb{R}[\mathbf{x}; x_n]$ is
*projectively delineable* on $S \subseteq \mathbb{R}^m$ if $Z_{\mathbb{RP}^1}(P, S)$ is a finite
disjoint union of graphs of continuous projective root functions with constant positive
projective root multiplicities (with respect to $\deg_{x_n}(P)$). -/
def IsProjDelineable {m : ℕ} (P : PolyMv m) (S : Set (Fin m → ℝ)) : Prop :=
  ∃ (k : ℕ) (θ : Fin k → S → RP1) (mult : Fin k → ℕ),
    (∀ i, Continuous (θ i)) ∧
    Pairwise (fun i j ↦ ∀ x : S, θ i x ≠ θ j x) ∧
    zeroSetProj P S = ⋃ i : Fin k, graphOn S (θ i) ∧
    ∀ i, 0 < mult i ∧ ∀ x : S, projRootMultPoly P.natDegree (evalAt x.1 P) (θ i x) = mult i

/-- Order-invariant projective delineability (`proj-del.tex`, Section 5): projective delineability
together with constant ambient vanishing order of $H^{\deg_{x_n}(P)}(P)$ along each section. -/
def IsProjDelineableOrderInvariant {m : ℕ} (P : PolyMv m) (S : Set (Fin m → ℝ)) : Prop :=
  ∃ (k : ℕ) (θ : Fin k → S → RP1) (mult : Fin k → ℕ),
    (∀ i, Continuous (θ i)) ∧
    Pairwise (fun i j ↦ ∀ x : S, θ i x ≠ θ j x) ∧
    zeroSetProj P S = ⋃ i : Fin k, graphOn S (θ i) ∧
    (∀ i, 0 < mult i ∧ ∀ x : S, projRootMultPoly P.natDegree (evalAt x.1 P) (θ i x) = mult i) ∧
    ∀ i, ∀ x y : S, projOrderAt (homogenize P.natDegree P) x.1 (θ i x) =
      projOrderAt (homogenize P.natDegree P) y.1 (θ i y)

lemma IsProjDelineableOrderInvariant.isProjDelineable {m : ℕ} {P : PolyMv m}
    {S : Set (Fin m → ℝ)} (h : IsProjDelineableOrderInvariant P S) : IsProjDelineable P S :=
  let ⟨k, θ, mult, hc, hpw, hz, hm, _⟩ := h; ⟨k, θ, mult, hc, hpw, hz, hm⟩

lemma isDelineable_empty {m : ℕ} (P : PolyMv m) : IsDelineable P ∅ :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, fun i ↦ i.elim0⟩

lemma isProjDelineable_empty {m : ℕ} (P : PolyMv m) : IsProjDelineable P ∅ :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, fun i ↦ i.elim0⟩

/-- Bridge from `TauCeti.Delineation` to classical delineability `IsDelineable`. -/
theorem isDelineable_of_tauCetiDelineation {m : ℕ} {P : PolyMv m} {S : Set (Fin m → ℝ)}
    (D : TauCeti.Delineation (fun (_ : Unit) (x : S) ↦ evalAt x.1 P))
    (hP : ∀ x ∈ S, evalAt x P ≠ 0) : IsDelineable P S := by
  refine ⟨D.count, D.root, D.multiplicity (), D.continuous_root,
    fun i j hij x ↦ (D.strictMono_root x).injective.ne hij, ?_, fun i ↦ ?_⟩
  · ext ⟨x, u⟩
    simp only [mem_zeroSetReal_iff, mem_iUnion, mem_graphOn_iff]
    refine ⟨fun ⟨hx, hr⟩ ↦ ?_, fun ⟨i, hx, hu⟩ ↦ ?_⟩
    · obtain ⟨i, hi⟩ := D.exists_root_eq () ⟨x, hx⟩ (hP x hx) u hr
      exact ⟨i, hx, hi.symm⟩
    · obtain ⟨⟨⟩, hpos⟩ := D.exists_multiplicity_pos i
      exact ⟨hx, hu ▸ ((D.multiplicity_pos_iff ⟨x, hx⟩).1 hpos).2⟩
  · obtain ⟨⟨⟩, hpos⟩ := D.exists_multiplicity_pos i
    exact ⟨hpos, fun x ↦ D.rootMultiplicity_root () i x⟩

/-- A delineable polynomial never nullifies on $S$. -/
lemma evalAt_ne_zero_of_isDelineable {m : ℕ} {P : PolyMv m} {S : Set (Fin m → ℝ)}
    (h : IsDelineable P S) : ∀ x ∈ S, evalAt x P ≠ 0 := by
  rcases h with ⟨k, θ, _, _, _, hzero, _⟩
  intro x hx h0
  refine not_surjective_finite_infinite (fun i : Fin k ↦ θ i ⟨x, hx⟩) fun u ↦ ?_
  have hmem : (x, u) ∈ zeroSetReal P S := ⟨hx, by simp [h0]⟩
  obtain ⟨i, _, hi⟩ := mem_iUnion.1 (hzero ▸ hmem)
  exact ⟨i, hi.symm⟩

/-- A projectively delineable polynomial never nullifies on $S$. -/
lemma evalAt_ne_zero_of_isProjDelineable {m : ℕ} {P : PolyMv m} {S : Set (Fin m → ℝ)}
    (h : IsProjDelineable P S) : ∀ x ∈ S, evalAt x P ≠ 0 := by
  rcases h with ⟨k, θ, _, _, _, hzero, _⟩
  intro x hx h0
  have : Infinite RP1 := Infinite.of_injective phi phi_injective
  refine not_surjective_finite_infinite (fun i : Fin k ↦ θ i ⟨x, hx⟩) fun p ↦ ?_
  have hmem : (x, p) ∈ zeroSetProj P S := ⟨hx, fun v _ _ ↦ by simp [h0, homogenize_zero]⟩
  obtain ⟨i, _, hi⟩ := mem_iUnion.1 (hzero ▸ hmem)
  exact ⟨i, hi.symm⟩

/-! ### Condition \eqref{eqn:etoile} and Remark `rem:etoile` (`proj-del.tex`, lines 38–47) -/

/-- Condition \eqref{eqn:etoile} of Proposition `prop:linkDelProjdel` (`proj-del.tex`, Section 4):
$k \le \deg_{x_n}(P)$, $c_{d_n - k}$ never vanishes on $S$, and $c_{d_n - j}$ vanishes on $S$ for
every $0 \le j < k$. -/
def HasConstInftyMult {m : ℕ} (P : PolyMv m) (S : Set (Fin m → ℝ)) (k : ℕ) : Prop :=
  k ≤ P.natDegree ∧
    ∀ x ∈ S, MvPolynomial.eval x (P.coeff (P.natDegree - k)) ≠ 0 ∧
      ∀ j < k, MvPolynomial.eval x (P.coeff (P.natDegree - j)) = 0

/-- Remark `rem:etoile` (`proj-del.tex`, Section 4): Condition \eqref{eqn:etoile} is equivalent to
$k \le \deg_{x_n}(P)$ and $E_{\mathbf{x}}(P) \neq 0$ admitting $\infty$ as a projective root of
multiplicity $k$ (with respect to $\deg_{x_n}(P)$) for every $\mathbf{x} \in S$. -/
theorem remark_etoile {m : ℕ} (P : PolyMv m) (S : Set (Fin m → ℝ)) (k : ℕ) :
    HasConstInftyMult P S k ↔
      k ≤ P.natDegree ∧
        ∀ x ∈ S, evalAt x P ≠ 0 ∧ projRootMultPoly P.natDegree (evalAt x P) infty = k := by
  constructor
  · rintro ⟨hk, hx_all⟩
    refine ⟨hk, fun x hx ↦ ?_⟩
    rcases hx_all x hx with ⟨hck, hzero⟩
    have hf_le : (evalAt x P).natDegree ≤ P.natDegree := natDegree_evalAt_le x P
    have hcoeff_ne : (evalAt x P).coeff (P.natDegree - k) ≠ 0 := by rwa [coeff_evalAt]
    have hf0 : evalAt x P ≠ 0 := fun h0 ↦ hcoeff_ne (by simp [h0])
    have hdeg_eq : (evalAt x P).natDegree = P.natDegree - k := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun r hr ↦ ?_
      by_cases hrd : P.natDegree < r
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf_le hrd)
      · have hc := hzero (P.natDegree - r) (by omega)
        rwa [show P.natDegree - (P.natDegree - r) = r by omega, ← coeff_evalAt] at hc
    exact ⟨hf0, by rw [projRootMultPoly_infty hf_le hf0, hdeg_eq]; omega⟩
  · rintro ⟨hk, hx_all⟩
    refine ⟨hk, fun x hx ↦ ?_⟩
    rcases hx_all x hx with ⟨hf0, hmult⟩
    have hf_le : (evalAt x P).natDegree ≤ P.natDegree := natDegree_evalAt_le x P
    rw [projRootMultPoly_infty hf_le hf0] at hmult
    have hdeg_eq : (evalAt x P).natDegree = P.natDegree - k := by omega
    exact ⟨by rw [← coeff_evalAt, ← hdeg_eq]; exact Polynomial.leadingCoeff_ne_zero.2 hf0,
      fun j hj ↦ by rw [← coeff_evalAt]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩

/-! ### Proposition `prop:linkDelProjdel` and Corollary `cor:linkDelProjdel` -/

private lemma isClopen_preimage_infty_of_projDel {m p : ℕ} {P : PolyMv m}
    {S : Set (Fin m → ℝ)} {θ : Fin p → S → RP1} (hθ_cont : ∀ i, Continuous (θ i))
    (hθ_pw : Pairwise (fun i j ↦ ∀ x : S, θ i x ≠ θ j x))
    (hθ_zero : zeroSetProj P S = ⋃ i : Fin p, graphOn S (θ i))
    (hlc : ∀ x ∈ S, MvPolynomial.eval x (P.coeff P.natDegree) = 0) :
    (∀ x : S, ∃ i : Fin p, θ i x = infty) ∧
      ∀ i : Fin p, IsClopen {x : S | θ i x = infty} := by
  have hcover : ∀ x : S, ∃ i : Fin p, θ i x = infty := fun x ↦ by
    obtain ⟨i, _, hi⟩ := mem_iUnion.1 (hθ_zero ▸ infty_mem_zeroSetProj_iff.2 ⟨x.2, hlc x.1 x.2⟩)
    exact ⟨i, hi.symm⟩
  refine ⟨hcover, fun i ↦ ⟨isClosed_singleton.preimage (hθ_cont i), ?_⟩⟩
  have hclosed : IsClosed (⋃ j : {j : Fin p // j ≠ i}, {x : S | θ j.1 x = infty}) :=
    isClosed_iUnion_of_finite fun j ↦ isClosed_singleton.preimage (hθ_cont j.1)
  have hcompl : {x : S | θ i x = infty} =
      (⋃ j : {j : Fin p // j ≠ i}, {x : S | θ j.1 x = infty})ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, Subtype.exists, not_exists]
    refine ⟨fun hi j hji hj ↦ hθ_pw hji x (hj.trans hi.symm), fun hnot ↦ ?_⟩
    obtain ⟨j, hj⟩ := hcover x
    by_contra hne; exact hnot j (fun h ↦ hne (h ▸ hj)) hj
  rw [hcompl]; exact hclosed.isOpen_compl

private lemma isDelineable_of_non_infty_sections {m q : ℕ} {P : PolyMv m} {S : Set (Fin m → ℝ)}
    {θ : Fin q → S → RP1} {mult : Fin q → ℕ}
    (hP_ne : ∀ x ∈ S, evalAt x P ≠ 0) (hcont : ∀ i, Continuous (θ i))
    (hpw : Pairwise (fun i j ↦ ∀ x : S, θ i x ≠ θ j x)) (hne : ∀ i (x : S), θ i x ≠ infty)
    (hcov : ∀ (x : S) (u : ℝ), (x.1, u) ∈ zeroSetReal P S ↔ ∃ i, θ i x = phi u)
    (hmult : ∀ i, 0 < mult i ∧ ∀ x : S,
      projRootMultPoly P.natDegree (evalAt x.1 P) (θ i x) = mult i) : IsDelineable P S := by
  let η : Fin q → S → ℝ := fun i x ↦ phiInv ⟨θ i x, hne i x⟩
  refine ⟨q, η, mult, fun i ↦ continuous_phiInv.comp ((hcont i).subtype_mk (hne i)),
    fun i j hij x hEq ↦ hpw hij x (by simpa [η] using congrArg phi hEq), ?_,
    fun i ↦ ⟨(hmult i).1, fun x ↦ ?_⟩⟩
  · ext ⟨x, u⟩
    simp only [mem_iUnion, mem_graphOn_iff]
    refine ⟨fun hxu ↦ ?_, fun ⟨i, hx, hu⟩ ↦ (hcov ⟨x, hx⟩ u).2 ⟨i, by rw [hu]; simp [η]⟩⟩
    obtain ⟨i, hi⟩ := (hcov ⟨x, hxu.1⟩ u).1 hxu
    have hsub : (⟨θ i ⟨x, hxu.1⟩, hne i ⟨x, hxu.1⟩⟩ : {p : RP1 // p ≠ infty}) =
        ⟨phi u, phi_ne_infty u⟩ := Subtype.ext hi
    exact ⟨i, hxu.1, by simp [η, hsub]⟩
  · rw [← projRootMultPoly_phi (natDegree_evalAt_le x.1 P) (hP_ne x.1 x.2)]
    simpa [η] using (hmult i).2 x

/-- Proposition `prop:linkDelProjdel` (`proj-del.tex`, Section 4): if $P$ satisfies Condition
\eqref{eqn:etoile} with multiplicity $k$ on $S$, then $P$ is projectively delineable on $S$ if
and only if $P$ is delineable on $S$. -/
theorem isProjDelineable_iff_isDelineable_of_hasConstInftyMult
    {m : ℕ} {P : PolyMv m} {S : Set (Fin m → ℝ)} {k : ℕ}
    (hk : HasConstInftyMult P S k) :
    IsProjDelineable P S ↔ IsDelineable P S := by
  obtain ⟨_, hfx⟩ := (remark_etoile P S k).1 hk
  have hP_ne : ∀ x ∈ S, evalAt x P ≠ 0 := fun x hx ↦ (hfx x hx).1
  constructor
  · rintro ⟨p, θ, mult, hθ_cont, hθ_pw, hθ_zero, hθ_mult⟩
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact isDelineable_empty P
    by_cases hk0 : k = 0
    · have hlc : ∀ x ∈ S, MvPolynomial.eval x (P.coeff P.natDegree) ≠ 0 := fun x hx ↦ by
        simpa [hk0] using (hk.2 x hx).1
      have hθ_ne : ∀ i (x : S), θ i x ≠ infty := fun i x hinf ↦ by
        have hmem : (x.1, infty) ∈ zeroSetProj P S := by
          rw [hθ_zero, mem_iUnion]; exact ⟨i, x.2, hinf.symm⟩
        exact hlc x.1 x.2 (infty_mem_zeroSetProj_iff.1 hmem).2
      refine isDelineable_of_non_infty_sections hP_ne hθ_cont hθ_pw hθ_ne (fun x u ↦ ?_) hθ_mult
      rw [← phi_mem_zeroSetProj_iff, hθ_zero, mem_iUnion]
      exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, x.2, hi.symm⟩⟩
    · have hlc : ∀ x ∈ S, MvPolynomial.eval x (P.coeff P.natDegree) = 0 := fun x hx ↦ by
        simpa using (hk.2 x hx).2 0 (Nat.pos_of_ne_zero hk0)
      obtain ⟨hcover, hclopen⟩ := isClopen_preimage_infty_of_projDel hθ_cont hθ_pw hθ_zero hlc
      obtain ⟨x₀, hx₀⟩ := hSne
      obtain ⟨i₀, hi₀⟩ := hcover ⟨x₀, hx₀⟩
      cases p with
      | zero => exact i₀.elim0
      | succ q =>
        let idx : S → Fin (q + 1) := fun x ↦ (hcover x).choose
        have hidx_inf : ∀ x : S, θ (idx x) x = infty := fun x ↦ (hcover x).choose_spec
        have hidx_eq : ∀ {i : Fin (q + 1)} {x : S}, θ i x = infty → idx x = i := fun hi ↦ by
          by_contra hne; exact hθ_pw hne _ ((hidx_inf _).trans hi.symm)
        let θ' : Fin (q + 1) → S → RP1 := fun j x ↦ θ (Equiv.swap (idx x) i₀ j) x
        have hθ'_cont : ∀ j, Continuous (θ' j) := fun j ↦
          continuous_iff_continuousAt.2 fun x ↦ by
            have hnhds : {y : S | θ (idx x) y = infty} ∈ 𝓝 x :=
              (hclopen (idx x)).isOpen.mem_nhds (hidx_inf x)
            have hEq : θ' j =ᶠ[𝓝 x] θ (Equiv.swap (idx x) i₀ j) := by
              filter_upwards [hnhds] with y hy; simp only [θ', hidx_eq hy]
            exact (hθ_cont (Equiv.swap (idx x) i₀ j)).continuousAt.congr hEq.symm
        have hθ'_i₀ : ∀ x : S, θ' i₀ x = infty := fun x ↦ by simp [θ', hidx_inf x]
        have hθ'_pw : Pairwise (fun j₁ j₂ ↦ ∀ x : S, θ' j₁ x ≠ θ' j₂ x) :=
          fun j₁ j₂ hne x ↦ hθ_pw ((Equiv.swap (idx x) i₀).injective.ne hne) x
        have hθ'_ne : ∀ {j : Fin (q + 1)}, j ≠ i₀ → ∀ x : S, θ' j x ≠ infty :=
          fun hj x hinf ↦ hθ'_pw hj x (hinf.trans (hθ'_i₀ x).symm)
        have hmult_inf : ∀ {i : Fin (q + 1)} {x : S}, θ i x = infty → mult i = k :=
          fun {i x} hi ↦ by rw [← (hθ_mult i).2 x, hi, (hfx x.1 x.2).2]
        have hθ'_mult : ∀ {j : Fin (q + 1)}, j ≠ i₀ → ∀ x : S,
            projRootMultPoly P.natDegree (evalAt x.1 P) (θ' j x) = mult j := fun {j} hj x ↦ by
          rw [show θ' j x = θ (Equiv.swap (idx x) i₀ j) x from rfl, (hθ_mult _).2 x]
          by_cases hji : j = idx x
          · subst hji; rw [Equiv.swap_apply_left, hmult_inf hi₀, hmult_inf (hidx_inf x)]
          · rw [Equiv.swap_apply_of_ne_of_ne hji hj]
        refine isDelineable_of_non_infty_sections hP_ne (fun r ↦ hθ'_cont (i₀.succAbove r))
          (fun r₁ r₂ hr x ↦ hθ'_pw (i₀.succAbove_right_injective.ne hr) x)
          (fun r x ↦ hθ'_ne (i₀.succAbove_ne r) x) (fun x u ↦ ?_)
          (fun r ↦ ⟨(hθ_mult (i₀.succAbove r)).1, hθ'_mult (i₀.succAbove_ne r)⟩)
        rw [← phi_mem_zeroSetProj_iff, hθ_zero, mem_iUnion]
        refine ⟨fun ⟨i, _, hi⟩ ↦ ?_, fun ⟨r, hr⟩ ↦
          ⟨Equiv.swap (idx x) i₀ (i₀.succAbove r), x.2, hr.symm⟩⟩
        dsimp only at hi
        let j : Fin (q + 1) := Equiv.swap (idx x) i₀ i
        have hj_eq : θ' j x = phi u := by simp [θ', j, hi.symm]
        have hj_ne : j ≠ i₀ := fun heq ↦ phi_ne_infty u ((heq ▸ hj_eq).symm.trans (hθ'_i₀ x))
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj_ne
        exact ⟨r, hr.symm ▸ hj_eq⟩
  · rintro ⟨p, η, mult, hη_cont, hη_pw, hη_zero, hη_mult⟩
    by_cases hk0 : k = 0
    · have hlc : ∀ x ∈ S, MvPolynomial.eval x (P.coeff P.natDegree) ≠ 0 := fun x hx ↦ by
        simpa [hk0] using (hk.2 x hx).1
      refine ⟨p, fun i x ↦ phi (η i x), mult, fun i ↦ continuous_phi.comp (hη_cont i),
        fun i j hij x ↦ phi_injective.ne (hη_pw hij x), ?_, fun i ↦ ⟨(hη_mult i).1, fun x ↦ ?_⟩⟩
      · rw [← liftPhi_image_zeroSetReal_eq_zeroSetProj_of_no_infty hlc, hη_zero, image_iUnion]
        exact iUnion_congr fun i ↦ image_prodMap_id_graphOn S (η i) phi
      · rw [projRootMultPoly_phi (natDegree_evalAt_le x.1 P) (hP_ne x.1 x.2), (hη_mult i).2 x]
    · have hlc : ∀ x ∈ S, MvPolynomial.eval x (P.coeff P.natDegree) = 0 := fun x hx ↦ by
        simpa using (hk.2 x hx).2 0 (Nat.pos_of_ne_zero hk0)
      let θ : Fin (p + 1) → S → RP1 := Fin.lastCases (fun _ ↦ infty) (fun i x ↦ phi (η i x))
      let mult' : Fin (p + 1) → ℕ := Fin.lastCases k mult
      refine ⟨p + 1, θ, mult', fun i ↦ ?_, fun i j hij x ↦ ?_, ?_, fun i ↦ ?_⟩
      · refine i.lastCases ?_ fun j ↦ ?_
        · simp only [θ, Fin.lastCases_last]; exact continuous_const
        · simp only [θ, Fin.lastCases_castSucc]; exact continuous_phi.comp (hη_cont j)
      · revert hij
        refine i.lastCases ?_ fun i' ↦ ?_
        · refine j.lastCases (fun h ↦ (h rfl).elim) fun j' _ ↦ ?_
          simpa [θ] using (phi_ne_infty (η j' x)).symm
        · refine j.lastCases (fun _ ↦ by simpa [θ] using phi_ne_infty (η i' x)) fun j' hij ↦ ?_
          simpa [θ] using phi_injective.ne (hη_pw (fun hEq ↦ hij (congrArg Fin.castSucc hEq)) x)
      · ext ⟨x, q⟩
        simp only [mem_iUnion, mem_graphOn_iff]
        refine ⟨fun hxq ↦ ?_, fun ⟨i, hx, hq⟩ ↦ ?_⟩
        · by_cases hinf : q = infty
          · exact ⟨Fin.last p, hxq.1, by simp [θ, hinf]⟩
          · obtain ⟨i, hx, hi⟩ := mem_iUnion.1 (hη_zero ▸ phi_mem_zeroSetProj_iff.1
              (show (x, phi (phiInv ⟨q, hinf⟩)) ∈ zeroSetProj P S by simpa using hxq))
            exact ⟨i.castSucc, hx, by simp [θ, ← hi]⟩
        · rw [hq]
          refine i.lastCases (by simpa [θ] using infty_mem_zeroSetProj_iff.2 ⟨hx, hlc x hx⟩)
            fun j ↦ by
              have hreal : (x, η j ⟨x, hx⟩) ∈ zeroSetReal P S := by
                rw [hη_zero, mem_iUnion]; exact ⟨j, hx, rfl⟩
              simpa [θ] using phi_mem_zeroSetProj_iff.2 hreal
      · refine i.lastCases ?_ fun j ↦ ?_
        · simp only [θ, mult', Fin.lastCases_last]
          exact ⟨Nat.pos_of_ne_zero hk0, fun x ↦ (hfx x.1 x.2).2⟩
        · simp only [θ, mult', Fin.lastCases_castSucc]
          exact ⟨(hη_mult j).1, fun x ↦ by
            rw [projRootMultPoly_phi (natDegree_evalAt_le x.1 P) (hP_ne x.1 x.2), (hη_mult j).2 x]⟩

/-- Corollary `cor:linkDelProjdel` (item 1, `proj-del.tex`, Section 4): if the leading coefficient
$c_{d_n}$ of $P$ never vanishes on $S$, then $P$ is projectively delineable on $S$ if and only if
$P$ is delineable on $S$. -/
theorem isProjDelineable_iff_isDelineable_of_leadingCoeff_ne_zero
    {m : ℕ} {P : PolyMv m} {S : Set (Fin m → ℝ)}
    (hlc : ∀ x ∈ S, MvPolynomial.eval x (P.coeff P.natDegree) ≠ 0) :
    IsProjDelineable P S ↔ IsDelineable P S :=
  isProjDelineable_iff_isDelineable_of_hasConstInftyMult
    ⟨Nat.zero_le _, fun x hx ↦ ⟨by simpa using hlc x hx, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩⟩

/-- Corollary `cor:linkDelProjdel` (item 2, `proj-del.tex`, Section 4): if $S$ is connected
(more generally, preconnected), the leading coefficient $c_{d_n}$ of $P$ vanishes identically on
$S$, and $P$ is projectively delineable on $S$, then $P$ is delineable on $S$. -/
theorem isDelineable_of_isProjDelineable_of_leadingCoeff_eq_zero
    {m : ℕ} {P : PolyMv m} {S : Set (Fin m → ℝ)}
    (hS : IsPreconnected S)
    (hlc : ∀ x ∈ S, MvPolynomial.eval x (P.coeff P.natDegree) = 0)
    (hproj : IsProjDelineable P S) :
    IsDelineable P S := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact isDelineable_empty P
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have hP_ne : ∀ x ∈ S, evalAt x P ≠ 0 := evalAt_ne_zero_of_isProjDelineable hproj
  rcases hproj with ⟨p, θ, mult, hθ_cont, hθ_pw, hθ_zero, hθ_mult⟩
  obtain ⟨hcover, hclopen⟩ := isClopen_preimage_infty_of_projDel hθ_cont hθ_pw hθ_zero hlc
  obtain ⟨x₀, hx₀⟩ := hSne
  obtain ⟨i₀, hi₀⟩ := hcover ⟨x₀, hx₀⟩
  have huniv : {x : S | θ i₀ x = infty} = Set.univ :=
    (isClopen_iff.1 (hclopen i₀)).resolve_left (Set.Nonempty.ne_empty ⟨⟨x₀, hx₀⟩, hi₀⟩)
  have hθ_inf : ∀ x : S, θ i₀ x = infty := fun x ↦ by
    have hx : x ∈ {y : S | θ i₀ y = infty} := huniv.symm ▸ mem_univ x
    exact hx
  have hmult_le : mult i₀ ≤ P.natDegree := by
    rw [← (hθ_mult i₀).2 ⟨x₀, hx₀⟩, hθ_inf ⟨x₀, hx₀⟩,
      projRootMultPoly_infty (natDegree_evalAt_le x₀ P) (hP_ne x₀ hx₀)]
    exact Nat.sub_le _ _
  have hconst : HasConstInftyMult P S (mult i₀) :=
    (remark_etoile P S (mult i₀)).2 ⟨hmult_le, fun x hx ↦
      ⟨hP_ne x hx, by rw [← hθ_inf ⟨x, hx⟩, (hθ_mult i₀).2 ⟨x, hx⟩]⟩⟩
  exact (isProjDelineable_iff_isDelineable_of_hasConstInftyMult hconst).1
    ⟨p, θ, mult, hθ_cont, hθ_pw, hθ_zero, hθ_mult⟩

/-! ### Example `ex:cub-hyp1` and Section 4 Counterexamples (`proj-del.tex`, lines 31–81) -/

private noncomputable def pt1 (a : ℝ) : RP1 :=
  mk ℝ ![1, a] ((vec2_ne_zero_iff 1 a).2 (Or.inl one_ne_zero))

private lemma continuous_pt1 : Continuous pt1 :=
  Projectivization.continuous_mk (continuous_pi fun i ↦ by fin_cases i <;> fun_prop) _

private lemma natDegree_C_mul_X_sub_one_le (a : ℝ) :
    (Polynomial.C a * Polynomial.X - 1 : ℝ[X]).natDegree ≤ 1 := by
  rw [sub_eq_add_neg, ← Polynomial.C_1, ← map_neg]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simpa using Polynomial.natDegree_C_mul_X_pow_le a 1) (by simp))

private lemma C_mul_X_sub_one_ne_zero (a : ℝ) :
    (Polynomial.C a * Polynomial.X - 1 : ℝ[X]) ≠ 0 := fun h0 ↦ by
  have := congrArg (Polynomial.eval 0) h0; norm_num at this

private lemma projRootMultPoly_C_mul_X_sub_one (a : ℝ) (p : RP1) :
    projRootMultPoly 1 (Polynomial.C a * Polynomial.X - 1) p =
      let _ := Classical.propDecidable
      if p = pt1 a then 1 else 0 := by
  classical
  have hf_le := natDegree_C_mul_X_sub_one_le a
  have hf0 := C_mul_X_sub_one_ne_zero a
  by_cases ha : a = 0
  · subst ha
    have hpt : pt1 0 = infty := rfl
    by_cases hp : p = infty
    · subst hp
      rw [hpt, ite_eq_left rfl, projRootMultPoly_infty hf_le hf0]; simp
    · have hp_eq : p = phi (phiInv ⟨p, hp⟩) := (phi_phiInv ⟨p, hp⟩).symm
      rw [hpt, ite_eq_right hp, hp_eq, projRootMultPoly_phi hf_le hf0, map_zero, zero_mul,
        zero_sub, ← Polynomial.C_1, ← map_neg, Polynomial.rootMultiplicity_C]
  · have hpt : pt1 a = phi a⁻¹ := by
      rw [pt1, phi_def, mk_eq_mk_iff']
      refine ⟨a, ?_⟩
      ext i; fin_cases i
      · change a * a⁻¹ = 1; exact mul_inv_cancel₀ ha
      · change a * 1 = a; ring
    have hfac : Polynomial.C a * Polynomial.X - 1 =
        Polynomial.C a * (Polynomial.X - Polynomial.C a⁻¹) := by
      rw [mul_sub, ← map_mul, mul_inv_cancel₀ ha, map_one]
    by_cases hp : p = infty
    · subst hp
      rw [hpt, ite_eq_right (phi_ne_infty a⁻¹).symm, projRootMultPoly_infty hf_le hf0, hfac,
        Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X_sub_C]
    · have hp_eq : p = phi (phiInv ⟨p, hp⟩) := (phi_phiInv ⟨p, hp⟩).symm
      rw [hpt, hp_eq, projRootMultPoly_phi hf_le hf0, hfac,
        Polynomial.rootMultiplicity_C_mul ha, Polynomial.rootMultiplicity_X_sub_C,
        phi_injective.eq_iff]

private lemma isProjRootPoly_C_mul_X_sub_one (a : ℝ) (p : RP1) :
    IsProjRootPoly 1 (Polynomial.C a * Polynomial.X - 1) p ↔ p = pt1 a := by
  rw [← projRootMultPoly_pos_iff (natDegree_C_mul_X_sub_one_le a) (C_mul_X_sub_one_ne_zero a),
    projRootMultPoly_C_mul_X_sub_one]
  by_cases h : p = pt1 a <;> simp [h]

private lemma projRootMultPoly_X_add_C (b : ℝ) (p : RP1) :
    projRootMultPoly 1 (Polynomial.X + Polynomial.C b) p =
      let _ := Classical.propDecidable
      if p = phi (-b) then 1 else 0 := by
  classical
  have hfac : Polynomial.X + Polynomial.C b = Polynomial.X - Polynomial.C (-b) := by simp
  have hle : (Polynomial.X + Polynomial.C b : ℝ[X]).natDegree ≤ 1 := by rw [hfac]; simp
  have hne : (Polynomial.X + Polynomial.C b : ℝ[X]) ≠ 0 := hfac ▸ Polynomial.X_sub_C_ne_zero (-b)
  by_cases hp : p = infty
  · subst hp
    rw [ite_eq_right (phi_ne_infty (-b)).symm, projRootMultPoly_infty hle hne, hfac,
      Polynomial.natDegree_X_sub_C]
  · have hp_eq : p = phi (phiInv ⟨p, hp⟩) := (phi_phiInv ⟨p, hp⟩).symm
    rw [hp_eq, projRootMultPoly_phi hle hne, hfac,
      Polynomial.rootMultiplicity_X_sub_C, phi_injective.eq_iff]

private lemma isProjRootPoly_X_add_C (b : ℝ) (p : RP1) :
    IsProjRootPoly 1 (Polynomial.X + Polynomial.C b) p ↔ p = phi (-b) := by
  have hfac : Polynomial.X + Polynomial.C b = Polynomial.X - Polynomial.C (-b) := by simp
  rw [← projRootMultPoly_pos_iff (by rw [hfac]; simp) (hfac ▸ Polynomial.X_sub_C_ne_zero (-b)),
    projRootMultPoly_X_add_C]
  by_cases h : p = phi (-b) <;> simp [h]

private lemma homogenize_ne_zero_of_ne_zero {d : ℕ} {f : ℝ[X]} (hd : f.natDegree ≤ d)
    (hf : f ≠ 0) : homogenize d f ≠ 0 := fun h ↦ hf (by rw [← pullback_homogenize hd, h, map_zero])

private lemma isDelineable_of_no_real_roots {m : ℕ} {P : PolyMv m} {S : Set (Fin m → ℝ)}
    (h : ∀ x ∈ S, ∀ u : ℝ, ¬ (evalAt x P).IsRoot u) : IsDelineable P S :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
    by ext ⟨x, u⟩; exact ⟨fun ⟨hx, hr⟩ ↦ (h x hx u hr).elim, fun hz ↦ by simp at hz⟩,
    fun i ↦ i.elim0⟩

/-- Example `ex:cub-hyp1` (`proj-del.tex`, Section 4): $P(x_1, x_2) = (x_1 x_2 - 1)(x_2 + x_1^3)$
is projectively delineable on $\mathbb{R}$ with simple projective root functions
$\theta_1(x_1) = (1 : x_1)$ and $\theta_2(x_1) = (-x_1^3 : 1)$. -/
theorem example_cub_hyp1 :
    let x₁ : MvPoly 1 := MvPolynomial.X 0
    let P : PolyMv 1 :=
      (Polynomial.C x₁ * Polynomial.X - 1) * (Polynomial.X + Polynomial.C (x₁ ^ 3))
    let θ₁ : ↥(Set.univ : Set (Fin 1 → ℝ)) → RP1 := fun x ↦
      mk ℝ ![1, x.1 0] ((vec2_ne_zero_iff 1 (x.1 0)).2 (Or.inl one_ne_zero))
    let θ₂ : ↥(Set.univ : Set (Fin 1 → ℝ)) → RP1 := fun x ↦ phi (-(x.1 0) ^ 3)
    IsProjDelineable P Set.univ ∧
      Continuous θ₁ ∧ Continuous θ₂ ∧
      (∀ x : ↥(Set.univ : Set (Fin 1 → ℝ)), θ₁ x ≠ θ₂ x) ∧
      zeroSetProj P Set.univ = graphOn Set.univ θ₁ ∪ graphOn Set.univ θ₂ ∧
      ∀ x : ↥(Set.univ : Set (Fin 1 → ℝ)),
        projRootMultPoly P.natDegree (evalAt x.1 P) (θ₁ x) = 1 ∧
        projRootMultPoly P.natDegree (evalAt x.1 P) (θ₂ x) = 1 := by
  intro x₁ P θ₁ θ₂
  have hev : ∀ x : Fin 1 → ℝ, evalAt x P =
      (Polynomial.C (x 0) * Polynomial.X - 1) * (Polynomial.X + Polynomial.C ((x 0) ^ 3)) :=
    fun x ↦ by simp [P, x₁]
  have hdeg2 : ∀ t : ℝ, (Polynomial.X + Polynomial.C (t ^ 3) : ℝ[X]).natDegree ≤ 1 := fun t ↦
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hP_deg : P.natDegree = 2 := by
    refine le_antisymm ((natDegree_le_iff_forall_evalAt_le P).2 fun x ↦ by
      rw [hev x]; exact Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_C_mul_X_sub_one_le _) (hdeg2 _))) ?_
    refine le_trans ?_ (natDegree_evalAt_le ![1] P)
    rw [hev ![1], show (Polynomial.C (![1] 0) * Polynomial.X - 1) *
        (Polynomial.X + Polynomial.C ((![1] 0) ^ 3)) =
        (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) by simp,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hcont₁ : Continuous θ₁ :=
    continuous_pt1.comp ((continuous_apply 0).comp continuous_subtype_val)
  have hcont₂ : Continuous θ₂ :=
    continuous_phi.comp (((continuous_apply 0).comp continuous_subtype_val).pow 3).neg
  have hne : ∀ x : ↥(Set.univ : Set (Fin 1 → ℝ)), θ₁ x ≠ θ₂ x := fun x hEq ↦ by
    dsimp only [θ₁, θ₂] at hEq
    rw [phi_def, mk_eq_mk_iff'] at hEq
    obtain ⟨c, hc⟩ := hEq
    have h0 : c * -(x.1 0) ^ 3 = 1 := by simpa [iota_zero] using congrFun hc 0
    have h1 : c * 1 = x.1 0 := by simpa [iota_one] using congrFun hc 1
    have h4 : -((x.1 0) ^ 2) ^ 2 = 1 := by linear_combination h0 + (x.1 0) ^ 3 * h1
    nlinarith [sq_nonneg ((x.1 0) ^ 2)]
  have hhom_fac : ∀ x : Fin 1 → ℝ, homogenize 2 (evalAt x P) =
      homogenize 1 (Polynomial.C (x 0) * Polynomial.X - 1) *
        homogenize 1 (Polynomial.X + Polynomial.C ((x 0) ^ 3)) := fun x ↦ by
    rw [hev x]
    exact homogenize_mul (d₁ := 1) (d₂ := 1) (natDegree_C_mul_X_sub_one_le _) (hdeg2 _)
  have hzero : zeroSetProj P Set.univ = graphOn Set.univ θ₁ ∪ graphOn Set.univ θ₂ := by
    ext ⟨x, p⟩
    simp only [mem_zeroSetProj_iff, hP_deg, mem_univ, true_and, mem_union, mem_graphOn_iff,
      exists_true_left]
    rw [isProjRootPoly_def, hhom_fac x, isProjRoot_mul_iff (isHomogeneous_homogenize 1 _)
      (isHomogeneous_homogenize 1 _), ← isProjRootPoly_def, ← isProjRootPoly_def]
    exact or_congr (isProjRootPoly_C_mul_X_sub_one (x 0) p) (isProjRootPoly_X_add_C ((x 0) ^ 3) p)
  have hmult : ∀ x : ↥(Set.univ : Set (Fin 1 → ℝ)),
      projRootMultPoly P.natDegree (evalAt x.1 P) (θ₁ x) = 1 ∧
      projRootMultPoly P.natDegree (evalAt x.1 P) (θ₂ x) = 1 := fun x ↦ by
    have hmul : ∀ p : RP1, projRootMultPoly 2 (evalAt x.1 P) p =
        projRootMultPoly 1 (Polynomial.C (x.1 0) * Polynomial.X - 1) p +
        projRootMultPoly 1 (Polynomial.X + Polynomial.C ((x.1 0) ^ 3)) p := fun p ↦ by
      rw [projRootMultPoly_def, hhom_fac x.1, projRootMultPoly_def, projRootMultPoly_def]
      exact projRootMult_mul (d₁ := 1) (d₂ := 1) (isHomogeneous_homogenize 1 _)
        (isHomogeneous_homogenize 1 _)
        (homogenize_ne_zero_of_ne_zero (natDegree_C_mul_X_sub_one_le _)
          (C_mul_X_sub_one_ne_zero _))
        (homogenize_ne_zero_of_ne_zero (hdeg2 _) (by
          rw [show Polynomial.X + Polynomial.C ((x.1 0) ^ 3) =
            Polynomial.X - Polynomial.C (-((x.1 0) ^ 3)) by simp]
          exact Polynomial.X_sub_C_ne_zero _)) p
    have hθ₁ : θ₁ x = pt1 (x.1 0) := rfl
    have hθ₂ : θ₂ x = phi (-(x.1 0) ^ 3) := rfl
    rw [hP_deg]
    refine ⟨?_, ?_⟩
    · rw [hmul, projRootMultPoly_C_mul_X_sub_one, projRootMultPoly_X_add_C,
        ← hθ₁, ← hθ₂, ite_eq_left rfl, ite_eq_right (hne x)]
    · rw [hmul, projRootMultPoly_C_mul_X_sub_one, projRootMultPoly_X_add_C,
        ← hθ₁, ← hθ₂, ite_eq_right (hne x).symm, ite_eq_left rfl]
  refine ⟨⟨2, ![θ₁, θ₂], ![1, 1], fun i ↦ by fin_cases i <;> assumption,
    fun i j hij x ↦ by fin_cases i <;> fin_cases j <;> simp_all [(hne x).symm],
    by rw [hzero]; ext z; simp [Fin.exists_fin_two], fun i ↦ by
      fin_cases i
      · exact ⟨by norm_num, fun x ↦ (hmult x).1⟩
      · exact ⟨by norm_num, fun x ↦ (hmult x).2⟩⟩, hcont₁, hcont₂, hne, hzero, hmult⟩

/-- Section 4 counterexample (`proj-del.tex`, line 34): $P(x_1, x_2) = x_1^2 x_2^2 + 1$ is
delineable on $\mathbb{R}$ (with no real roots) but not projectively delineable on $\mathbb{R}$. -/
theorem counterexample_del_not_projdel :
    let P : PolyMv 1 := Polynomial.C ((MvPolynomial.X 0) ^ 2) * Polynomial.X ^ 2 + 1
    IsDelineable P Set.univ ∧ ¬ IsProjDelineable P Set.univ := by
  intro P
  have hP_coeff2 : P.coeff 2 = (MvPolynomial.X 0) ^ 2 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one,
      ↓reduceIte, OfNat.ofNat_ne_zero, add_zero]
  have hP_deg : P.natDegree = 2 := le_antisymm
    ((Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_C_mul_X_pow_le _ 2)
      (by simp)))
    (Polynomial.le_natDegree_of_ne_zero (hP_coeff2 ▸ fun h0 ↦ by
      have := congrArg (MvPolynomial.eval ![1]) h0; norm_num at this))
  have hno_real : ∀ (x : Fin 1 → ℝ) (u : ℝ), ¬ (evalAt x P).IsRoot u := fun x u hroot ↦ by
    rw [Polynomial.IsRoot] at hroot
    simp only [P, evalAt_add, evalAt_mul, evalAt_C, evalAt_pow, evalAt_X, evalAt_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, map_pow, MvPolynomial.eval_X] at hroot
    nlinarith [sq_nonneg (x 0 * u)]
  refine ⟨isDelineable_of_no_real_roots fun x _ ↦ hno_real x, ?_⟩
  rintro ⟨k, θ, _, _, _, hzero, _⟩
  have hinf0 : (![0], infty) ∈ zeroSetProj P Set.univ := by
    rw [infty_mem_zeroSetProj_iff, hP_deg, hP_coeff2]; simp
  obtain ⟨i, _, _⟩ := mem_iUnion.1 (hzero ▸ hinf0)
  have hmem1 : (![1], θ i ⟨![1], trivial⟩) ∈ zeroSetProj P Set.univ :=
    hzero.symm ▸ mem_iUnion.2 ⟨i, trivial, rfl⟩
  by_cases hp : θ i ⟨![1], trivial⟩ = infty
  · rw [hp, infty_mem_zeroSetProj_iff, hP_deg, hP_coeff2] at hmem1; norm_num at hmem1
  · have hreal : (![1], phiInv ⟨θ i ⟨![1], trivial⟩, hp⟩) ∈ zeroSetReal P Set.univ := by
      rw [← phi_mem_zeroSetProj_iff, phi_phiInv]; exact hmem1
    exact hno_real ![1] _ hreal.2

/-- Section 4 counterexample (`proj-del.tex`, line 34): $Q(x_1, x_2) = x_1 x_2 - 1$ is
projectively delineable on $\mathbb{R}$ (with root function $x_1 \mapsto (1 : x_1)$) but not
delineable on $\mathbb{R}$. -/
theorem counterexample_projdel_not_del :
    let Q : PolyMv 1 := Polynomial.C (MvPolynomial.X 0) * Polynomial.X - 1
    IsProjDelineable Q Set.univ ∧ ¬ IsDelineable Q Set.univ := by
  intro Q
  have hev : ∀ x : Fin 1 → ℝ, evalAt x Q = Polynomial.C (x 0) * Polynomial.X - 1 := fun x ↦ by
    simp [Q]
  have hQ_deg : Q.natDegree = 1 := by
    refine le_antisymm ((natDegree_le_iff_forall_evalAt_le Q).2 fun x ↦
      hev x ▸ natDegree_C_mul_X_sub_one_le (x 0)) ?_
    refine le_trans ?_ (natDegree_evalAt_le ![1] Q)
    rw [hev ![1], show Polynomial.C (![1] 0) * Polynomial.X - 1 =
      Polynomial.X - Polynomial.C (1 : ℝ) by simp, Polynomial.natDegree_X_sub_C]
  constructor
  · let θ : ↥(Set.univ : Set (Fin 1 → ℝ)) → RP1 := fun x ↦ pt1 (x.1 0)
    refine ⟨1, fun _ ↦ θ, fun _ ↦ 1,
      fun _ ↦ continuous_pt1.comp ((continuous_apply 0).comp continuous_subtype_val),
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_, fun _ ↦ ⟨by norm_num, fun x ↦ by
        rw [hQ_deg, hev x.1, projRootMultPoly_C_mul_X_sub_one]; simp [θ]⟩⟩
    ext ⟨x, p⟩
    simp only [mem_zeroSetProj_iff, hQ_deg, hev, mem_univ, true_and, mem_iUnion, mem_graphOn_iff,
      exists_true_left, exists_const]
    exact isProjRootPoly_C_mul_X_sub_one (x 0) p
  · rintro ⟨k, η, _, _, _, hzero, _⟩
    have hroot1 : (![1], (1 : ℝ)) ∈ zeroSetReal Q Set.univ := by
      simp [mem_zeroSetReal_iff, hev, Polynomial.IsRoot]
    obtain ⟨i, _, _⟩ := mem_iUnion.1 (hzero ▸ hroot1)
    have hroot0 : (![0], η i ⟨![0], trivial⟩) ∈ zeroSetReal Q Set.univ :=
      hzero.symm ▸ mem_iUnion.2 ⟨i, trivial, rfl⟩
    simp [mem_zeroSetReal_iff, hev, Polynomial.IsRoot] at hroot0

/-- Section 4 counterexample (`proj-del.tex`, line 65):
$P(x_1, x_2, x_3) = x_1 x_3^3 + (x_1^2 + x_2^2) x_3^2 + 1$ on $S = \{(x_1, x_2) \mid x_1 = 0\}$
has identically vanishing leading coefficient on $S$ and is delineable on $S$, yet is not
projectively delineable on $S$. -/
theorem counterexample_sign_invariant_lc :
    let x₁ : MvPoly 2 := MvPolynomial.X 0
    let x₂ : MvPoly 2 := MvPolynomial.X 1
    let P : PolyMv 2 :=
      Polynomial.C x₁ * Polynomial.X ^ 3 + Polynomial.C (x₁ ^ 2 + x₂ ^ 2) * Polynomial.X ^ 2 + 1
    let S : Set (Fin 2 → ℝ) := {x | x 0 = 0}
    (∀ x ∈ S, MvPolynomial.eval x (P.coeff P.natDegree) = 0) ∧
      IsDelineable P S ∧ ¬ IsProjDelineable P S := by
  intro x₁ x₂ P S
  have hP_coeff3 : P.coeff 3 = x₁ := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one,
      ↓reduceIte, show (3 : ℕ) ≠ 2 by decide, OfNat.ofNat_ne_zero, add_zero]
  have hP_deg : P.natDegree = 3 := le_antisymm
    ((Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_C_mul_X_pow_le _ 3)
        ((Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by omega)))) (by simp)))
    (Polynomial.le_natDegree_of_ne_zero (hP_coeff3 ▸ fun h0 ↦ by
      have := congrArg (MvPolynomial.eval ![1, 0]) h0; simp [x₁] at this))
  have hlc : ∀ x ∈ S, MvPolynomial.eval x (P.coeff P.natDegree) = 0 := fun x hx ↦ by
    rw [hP_deg, hP_coeff3, MvPolynomial.eval_X]; exact hx
  have hno_real : ∀ x ∈ S, ∀ u : ℝ, ¬ (evalAt x P).IsRoot u := fun x hx u hroot ↦ by
    rw [Polynomial.IsRoot] at hroot
    have hx0 : x 0 = 0 := hx
    simp only [P, x₁, x₂, evalAt_add, evalAt_mul, evalAt_C, evalAt_pow, evalAt_X, evalAt_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, map_add, map_pow, MvPolynomial.eval_X, hx0] at hroot
    nlinarith [sq_nonneg (x 1 * u)]
  refine ⟨hlc, isDelineable_of_no_real_roots hno_real, ?_⟩
  rintro ⟨k, θ, mult, _, _, hzero, hmult⟩
  have h0S : (![0, 0] : Fin 2 → ℝ) ∈ S := rfl
  have h1S : (![0, 1] : Fin 2 → ℝ) ∈ S := rfl
  obtain ⟨i, _, hi0⟩ := mem_iUnion.1 (hzero ▸ infty_mem_zeroSetProj_iff.2 ⟨h0S, hlc _ h0S⟩)
  have hmem1 : (![0, 1], θ i ⟨![0, 1], h1S⟩) ∈ zeroSetProj P S :=
    hzero.symm ▸ mem_iUnion.2 ⟨i, h1S, rfl⟩
  have hi1 : θ i ⟨![0, 1], h1S⟩ = infty := by
    by_contra hne
    have hreal : (![0, 1], phiInv ⟨θ i ⟨![0, 1], h1S⟩, hne⟩) ∈ zeroSetReal P S := by
      rw [← phi_mem_zeroSetProj_iff, phi_phiInv]; exact hmem1
    exact hno_real ![0, 1] h1S _ hreal.2
  have hm0 : mult i = 3 := by
    rw [← (hmult i).2 ⟨![0, 0], h0S⟩, ← hi0, hP_deg, show evalAt ![0, 0] P = 1 by simp [P, x₁, x₂],
      projRootMultPoly_infty (by simp) one_ne_zero]; simp
  have hm1 : mult i = 1 := by
    have hdeg1 : (Polynomial.X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
    have hne1 : (Polynomial.X ^ 2 + 1 : ℝ[X]) ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.eval 0) h0; norm_num at this
    rw [← (hmult i).2 ⟨![0, 1], h1S⟩, hi1, hP_deg,
      show evalAt ![0, 1] P = Polynomial.X ^ 2 + 1 by simp [P, x₁, x₂],
      projRootMultPoly_infty (by omega) hne1, hdeg1]
  omega

/-- Section 4 counterexample (`proj-del.tex`, lines 79–81):
$P(x_1, x_2) = (x_1 x_2 - 1)((x_1 - 1) x_2 - 1)^2$ on the disconnected set $S = \{0, 1\}$ has
identically vanishing leading coefficient on $S$ and is projectively delineable on $S$, yet is
not delineable on $S$. -/
theorem counterexample_cor_disconnected :
    let x₁ : MvPoly 1 := MvPolynomial.X 0
    let P : PolyMv 1 :=
      (Polynomial.C x₁ * Polynomial.X - 1) * (Polynomial.C (x₁ - 1) * Polynomial.X - 1) ^ 2
    let S : Set (Fin 1 → ℝ) := {![0], ![1]}
    (∀ x ∈ S, MvPolynomial.eval x (P.coeff P.natDegree) = 0) ∧
      IsProjDelineable P S ∧ ¬ IsDelineable P S := by
  intro x₁ P S
  have hev : ∀ x : Fin 1 → ℝ, evalAt x P =
      (Polynomial.C (x 0) * Polynomial.X - 1) * (Polynomial.C (x 0 - 1) * Polynomial.X - 1) ^ 2 :=
    fun x ↦ by simp [P, x₁]
  have hev0 : evalAt ![0] P = Polynomial.C (-1) * (Polynomial.X - Polynomial.C (-1)) ^ 2 := by
    rw [hev ![0]]; simp; ring
  have hev1 : evalAt ![1] P = Polynomial.X - Polynomial.C 1 := by
    rw [hev ![1]]; simp
  have hsq_le : ∀ t : ℝ, ((Polynomial.C t * Polynomial.X - 1 : ℝ[X]) ^ 2).natDegree ≤ 2 := fun t ↦
    Polynomial.natDegree_pow_le.trans (by have := natDegree_C_mul_X_sub_one_le t; omega)
  have hP_deg : P.natDegree = 3 := by
    refine le_antisymm ((natDegree_le_iff_forall_evalAt_le P).2 fun x ↦ by
      rw [hev x]; exact Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_C_mul_X_sub_one_le _) (hsq_le _))) ?_
    refine le_trans ?_ (natDegree_evalAt_le ![2] P)
    have hf1 : Polynomial.C (2 : ℝ) * Polynomial.X - 1 =
        Polynomial.C 2 * (Polynomial.X - Polynomial.C 2⁻¹) := by
      rw [mul_sub, ← map_mul]; norm_num
    rw [hev ![2], show (Polynomial.C (![2] 0) * Polynomial.X - 1) *
        (Polynomial.C (![2] 0 - 1) * Polynomial.X - 1) ^ 2 =
        (Polynomial.C (2 : ℝ) * Polynomial.X - 1) * (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 by
      norm_num, hf1, Polynomial.natDegree_mul
        (mul_ne_zero (Polynomial.C_ne_zero.2 (by norm_num)) (Polynomial.X_sub_C_ne_zero _))
        (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  have hlc : ∀ x ∈ S, MvPolynomial.eval x (P.coeff P.natDegree) = 0 := fun x hx ↦ by
    rw [hP_deg, ← coeff_evalAt]
    rcases hx with rfl | rfl
    · rw [hev0]; exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp))
    · rw [hev1]; exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_sub_C]; decide)
  refine ⟨hlc, ?_, ?_⟩
  · let θ₁ : S → RP1 := fun x ↦ pt1 (x.1 0)
    let θ₂ : S → RP1 := fun x ↦ pt1 (x.1 0 - 1)
    have hcont₁ : Continuous θ₁ :=
      continuous_pt1.comp ((continuous_apply 0).comp continuous_subtype_val)
    have hcont₂ : Continuous θ₂ :=
      continuous_pt1.comp (((continuous_apply 0).comp continuous_subtype_val).sub continuous_const)
    have hne : ∀ x : S, θ₁ x ≠ θ₂ x := fun x hEq ↦ by
      dsimp only [θ₁, θ₂, pt1] at hEq; rw [mk_eq_mk_iff'] at hEq
      obtain ⟨c, hc⟩ := hEq
      have h0 : c * 1 = 1 := by simpa using congrFun hc 0
      have h1 : c * (x.1 0 - 1) = x.1 0 := by simpa using congrFun hc 1
      rw [mul_one] at h0
      rw [h0, one_mul] at h1
      linarith
    have hhom_fac : ∀ x : Fin 1 → ℝ, homogenize 3 (evalAt x P) =
        homogenize 1 (Polynomial.C (x 0) * Polynomial.X - 1) *
          homogenize 1 (Polynomial.C (x 0 - 1) * Polynomial.X - 1) ^ 2 := fun x ↦ by
      rw [hev x, ← homogenize_pow (k := 2) (natDegree_C_mul_X_sub_one_le (x 0 - 1))]
      exact homogenize_mul (d₁ := 1) (d₂ := 2) (natDegree_C_mul_X_sub_one_le _) (hsq_le _)
    have hzero : zeroSetProj P S = ⋃ i : Fin 2, graphOn S (![θ₁, θ₂] i) := by
      ext ⟨x, p⟩
      simp only [mem_zeroSetProj_iff, hP_deg, mem_iUnion, mem_graphOn_iff, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases hx : x ∈ S
      · simp only [hx, true_and, exists_true_left]
        rw [isProjRootPoly_def, hhom_fac x, isProjRoot_mul_iff (isHomogeneous_homogenize 1 _)
          (by simpa using (isHomogeneous_homogenize 1 _).pow 2), sq,
          isProjRoot_mul_iff (isHomogeneous_homogenize 1 _) (isHomogeneous_homogenize 1 _), or_self,
          ← isProjRootPoly_def, ← isProjRootPoly_def]
        exact or_congr (isProjRootPoly_C_mul_X_sub_one (x 0) p)
          (isProjRootPoly_C_mul_X_sub_one (x 0 - 1) p)
      · simp [hx]
    have hmul_eq : ∀ (x : S) (p : RP1), projRootMultPoly 3 (evalAt x.1 P) p =
        projRootMultPoly 1 (Polynomial.C (x.1 0) * Polynomial.X - 1) p +
        2 * projRootMultPoly 1 (Polynomial.C (x.1 0 - 1) * Polynomial.X - 1) p := fun x p ↦ by
      have hne0 := homogenize_ne_zero_of_ne_zero (natDegree_C_mul_X_sub_one_le (x.1 0))
        (C_mul_X_sub_one_ne_zero _)
      have hne1 := homogenize_ne_zero_of_ne_zero (natDegree_C_mul_X_sub_one_le (x.1 0 - 1))
        (C_mul_X_sub_one_ne_zero _)
      rw [projRootMultPoly_def, hhom_fac x.1,
        projRootMult_mul (d₁ := 1) (d₂ := 2) (isHomogeneous_homogenize 1 _)
          (by simpa using (isHomogeneous_homogenize 1 _).pow 2) hne0 (pow_ne_zero 2 hne1),
        projRootMult_pow (d := 1) (k := 2) (isHomogeneous_homogenize 1 _) hne1,
        ← projRootMultPoly_def, ← projRootMultPoly_def]
    refine ⟨2, ![θ₁, θ₂], ![1, 2], fun i ↦ by fin_cases i <;> assumption,
      fun i j hij x ↦ by fin_cases i <;> fin_cases j <;> simp_all [(hne x).symm], hzero, fun i ↦ ?_⟩
    fin_cases i
    · refine ⟨by norm_num, fun x ↦ ?_⟩
      change projRootMultPoly P.natDegree (evalAt x.1 P) (θ₁ x) = 1
      rw [hP_deg, hmul_eq, projRootMultPoly_C_mul_X_sub_one, projRootMultPoly_C_mul_X_sub_one,
        ite_eq_left rfl, ite_eq_right (hne x)]
    · refine ⟨by norm_num, fun x ↦ ?_⟩
      change projRootMultPoly P.natDegree (evalAt x.1 P) (θ₂ x) = 2
      rw [hP_deg, hmul_eq, projRootMultPoly_C_mul_X_sub_one, projRootMultPoly_C_mul_X_sub_one,
        ite_eq_right (hne x).symm, ite_eq_left rfl]
  · rintro ⟨k, η, mult, _, _, hzero, hmult⟩
    have h0S : (![0] : Fin 1 → ℝ) ∈ S := Or.inl rfl
    have h1S : (![1] : Fin 1 → ℝ) ∈ S := Or.inr rfl
    have hmem0 : (![0], (-1 : ℝ)) ∈ zeroSetReal P S := ⟨h0S, by rw [hev0, Polynomial.IsRoot]; simp⟩
    obtain ⟨i, _, hi0⟩ := mem_iUnion.1 (hzero ▸ hmem0)
    have hmem1 : (![1], η i ⟨![1], h1S⟩) ∈ zeroSetReal P S :=
      hzero.symm ▸ mem_iUnion.2 ⟨i, h1S, rfl⟩
    have hi1 : η i ⟨![1], h1S⟩ = 1 := by
      have hroot := hmem1.2
      rw [hev1, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] at hroot
      exact hroot
    have hm0 : mult i = 2 := by
      rw [← (hmult i).2 ⟨![0], h0S⟩, ← hi0, hev0,
        Polynomial.rootMultiplicity_C_mul (show (-1 : ℝ) ≠ 0 by norm_num), sq,
        Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
          (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C, ite_eq_left rfl]
    have hm1 : mult i = 1 := by
      rw [← (hmult i).2 ⟨![1], h1S⟩, hi1, hev1,
        Polynomial.rootMultiplicity_X_sub_C, ite_eq_left rfl]
    omega

end Papers.arxiv_2411_13300
