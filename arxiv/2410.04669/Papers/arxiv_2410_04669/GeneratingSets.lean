module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A lift of chromatic
   symmetric functions to NSym", arXiv:2410.04669 (arXiv:2410.04669v1),
   https://arxiv.org/abs/2410.04669. Original paper copyright (c) 2024 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04669.Projection
public import PaperLib.Combinatorics.SimpleGraph.ChromaticSymmetric.GeneratingSets

/-!
# Chromatic Generating Sets for $\mathrm{NSym}$ (`arXiv:2410.04669v1`)

This module formalizes Section 3.3 ("Chromatic generating sets") of John M. Campbell,
*"A lift of chromatic symmetric functions to $\textsf{NSym}$"* (`arXiv:2410.04669v1`):

1. **Theorem 3 (`Papers.arxiv_2410_04669.cho_van_willigenburg_algEquiv`,
   `Papers.arxiv_2410_04669.cho_van_willigenburg_algIndep`,
   `Papers.arxiv_2410_04669.cho_van_willigenburg_adjoin`)**:
   Over any commutative $\mathbb{Q}$-algebra $R$ (in particular any field of characteristic $0$),
   any family $\{G_n\}_{n \in \mathbb{N}_+}$ of connected finite simple graphs with $|V(G_n)| = n$
   satisfies $\Lambda_R = R[X_{G_1}, X_{G_2}, \dots]$ with $\{X_{G_n}\}$ algebraically
   independent over $R$.
2. **Theorem 4 (`Papers.arxiv_2410_04669.chromaticNSymAlgEquiv`,
   `Papers.arxiv_2410_04669.freeAlgebra_lift_injective_chromaticNSym`,
   `Papers.arxiv_2410_04669.adjoin_range_chromaticNSym`)**:
   Over any commutative $\mathbb{Q}$-algebra $R$ (and any characteristic-$0$ field $k$), for any
   sequence $\{D_n\}_{n \in \mathbb{N}_+}$ of finite loopless digraphs
   (`hLoopless : ∀ n, (D n).IsLoopless`) with $|V(D_n)| = n$ and connected underlying simple graph
   `(D n).toSimpleGraphInclusive`, constructing the $R$-algebra isomorphism
   `FreeAlgebra R ℕ+ ≃ₐ[R] NSym R` sending `FreeAlgebra.ι R n ↦ chromaticNSym R (D n)`, proving
   noncommutative algebraic independence (`Function.Injective (FreeAlgebra.lift R ...)`) and free
   generation (`Algebra.adjoin R (Set.range fun n ↦ chromaticNSym R (D n)) = ⊤`).
3. **Example 8 (`Papers.arxiv_2410_04669.inwardStarDigraph`,
   `Papers.arxiv_2410_04669.chromaticNSym_inwardStarDigraph`,
   `Papers.arxiv_2410_04669.inwardStarAlgEquiv`)**:
   Defining the inwardly directed star graph $\mathbf{S}_n$ with center $0$ and arcs $i \to 0$
   for $i \ne 0$, proving the closed $\Psi$-expansion
   $$\mathbf{X}_{\mathbf{S}_{n+1}} =
     \sum_{i = 0}^{n} (-1)^i \binom{n}{i} \Psi_{(1^{n - i}, i + 1)},$$
   verifying $\chi(\mathbf{X}_{\mathbf{S}_{n+1}}) = X_{S_{n+1}}$, and instantiating Theorem 4 on
   $\{\mathbf{S}_n\}_{n \in \mathbb{N}_+}$ over $\mathbb{Q}$ and any characteristic-$0$ field.

## Main declarations

- `Papers.arxiv_2410_04669.cho_van_willigenburg_algEquiv`,
  `Papers.arxiv_2410_04669.cho_van_willigenburg_algEquiv_apply`,
  `Papers.arxiv_2410_04669.cho_van_willigenburg_algIndep`,
  `Papers.arxiv_2410_04669.cho_van_willigenburg_adjoin`
- `Papers.arxiv_2410_04669.coeffPsi_singleton_chromaticNSym`,
  `Papers.arxiv_2410_04669.chromaticNSymAlgEquiv`,
  `Papers.arxiv_2410_04669.chromaticNSymAlgEquiv_apply`,
  `Papers.arxiv_2410_04669.freeAlgebra_lift_injective_chromaticNSym`,
  `Papers.arxiv_2410_04669.adjoin_range_chromaticNSym`
- `Papers.arxiv_2410_04669.inwardStarDigraph`,
  `Papers.arxiv_2410_04669.inwardStarDigraph_isLoopless`,
  `Papers.arxiv_2410_04669.inwardStarDigraph_toSimpleGraphInclusive`,
  `Papers.arxiv_2410_04669.inwardStarDigraph_connected`,
  `Papers.arxiv_2410_04669.inwardStarHookComp`,
  `Papers.arxiv_2410_04669.chromaticNSym_inwardStarDigraph`,
  `Papers.arxiv_2410_04669.inwardStar_projection`,
  `Papers.arxiv_2410_04669.inwardStarAlgEquiv`,
  `Papers.arxiv_2410_04669.inwardStarAlgEquivField`

## Source correspondence

- `main.tex` (`arXiv:2410.04669v1`), Section 3.3:
  - Theorem 3 (`\label{theoremCvW}`, `main.tex:640-647`, Eq. `\eqref{SymgenXG}`):
    `cho_van_willigenburg_algEquiv`, `cho_van_willigenburg_algIndep`,
    `cho_van_willigenburg_adjoin`.
  - Standing loopless digraph hypothesis (`main.tex:649-650`): `hLoopless : ∀ n, (D n).IsLoopless`.
  - Theorem 4 (`\label{20241003q4q4q1qAqM1az}`, `main.tex:652-681`):
    `chromaticNSymAlgEquiv`, `freeAlgebra_lift_injective_chromaticNSym`,
    `adjoin_range_chromaticNSym`.
  - Example 8 (`main.tex:683-700`, Eq. `\eqref{Xstarp}`): `SimpleGraph.chromaticSymm_starGraph`,
    `inwardStarDigraph`, `chromaticNSym_inwardStarDigraph`, `inwardStar_projection`,
    `inwardStarAlgEquiv`, `inwardStarAlgEquivField`.

## Formalization Notes

None for the statements in this module.
-/

public section

namespace Papers.arxiv_2410_04669

open Digraph Finset NSym TauCeti

section GeneratingSets

/-- **Theorem 3** (Cho--van Willigenburg, `main.tex:640-647`):
over any commutative $\mathbb{Q}$-algebra $R$ (in particular any field of characteristic $0$),
a family $\{G_n\}_{n \in \mathbb{N}_+}$ of connected finite simple graphs with $|V(G_n)| = n$
induces an $R$-algebra isomorphism $R[X_1, X_2, \dots] \xrightarrow{\sim} \Lambda_R$ sending
$X_n \mapsto X_{G_n}$; hence the $\{X_{G_n}\}_{n \in \mathbb{N}_+}$ are algebraically independent
and generate $\Lambda_R$. -/
noncomputable def cho_van_willigenburg_algEquiv (R : Type*) [CommRing R] [Algebra ℚ R]
    {V : ℕ+ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (hconn : ∀ n, (G n).Connected) (hcard : ∀ n, Fintype.card (V n) = (n : ℕ)) :
    MvPolynomial ℕ+ R ≃ₐ[R] SymmetricFunction R :=
  SimpleGraph.chromaticSymmAlgEquiv G hconn hcard

/-- Evaluation of `cho_van_willigenburg_algEquiv` via `MvPolynomial.aeval`. -/
@[simp, grind =] theorem cho_van_willigenburg_algEquiv_apply (R : Type*) [CommRing R]
    [Algebra ℚ R] {V : ℕ+ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (hconn : ∀ n, (G n).Connected) (hcard : ∀ n, Fintype.card (V n) = (n : ℕ))
    (p : MvPolynomial ℕ+ R) :
    cho_van_willigenburg_algEquiv R G hconn hcard p =
      MvPolynomial.aeval (fun n ↦ SimpleGraph.chromaticSymm R (G n)) p := by
  rw [cho_van_willigenburg_algEquiv, SimpleGraph.chromaticSymmAlgEquiv_apply]

/-- **Theorem 3** (algebraic independence): $\{X_{G_n}\}_{n \in \mathbb{N}_+}$ is algebraically
independent over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem cho_van_willigenburg_algIndep (R : Type*) [CommRing R] [Algebra ℚ R]
    {V : ℕ+ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (hconn : ∀ n, (G n).Connected) (hcard : ∀ n, Fintype.card (V n) = (n : ℕ)) :
    AlgebraicIndependent R (fun n : ℕ+ ↦ SimpleGraph.chromaticSymm R (G n)) :=
  SimpleGraph.algebraicIndependent_chromaticSymm G hconn hcard

/-- **Theorem 3** (generation): $\Lambda_R = R[X_{G_1}, X_{G_2}, \dots]$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem cho_van_willigenburg_adjoin (R : Type*) [CommRing R] [Algebra ℚ R]
    {V : ℕ+ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (hconn : ∀ n, (G n).Connected) (hcard : ∀ n, Fintype.card (V n) = (n : ℕ)) :
    Algebra.adjoin R (Set.range fun n : ℕ+ ↦ SimpleGraph.chromaticSymm R (G n)) = ⊤ :=
  SimpleGraph.adjoin_range_chromaticSymm G hconn hcard

/-- For any finite loopless digraph $D$ on `V` with `|V| = n` ($n \in \mathbb{N}_+$), the
coefficient of $\Psi_{[n]}$ in `chromaticNSym R D` equals the connected spanning signed count of
the underlying undirected graph $G = D.\mathrm{toSimpleGraphInclusive}$. -/
theorem coeffPsi_singleton_chromaticNSym {V : Type*} [Fintype V] (R : Type*) [CommRing R]
    [Algebra ℚ R] (D : Digraph V) (hD : D.IsLoopless) (n : ℕ+)
    (hcard : Fintype.card V = (n : ℕ)) :
    NSym.coeffPsi R [n] (chromaticNSym R D) =
      (SimpleGraph.connectedSpanningSignedCount D.toSimpleGraphInclusive : R) := by
  have hhom : NSym.IsHomogeneous (n : ℕ) (chromaticNSym R D) := by
    rw [← hcard]
    exact isHomogeneous_chromaticNSym R D
  rw [NSym.coeffPsi_singleton_eq_stablePsumBasis_repr hhom,
    forgetToSym_chromaticNSym R D hD, SimpleGraph.chromaticSymm_def]
  have hne : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ n.pos)
  have hrepr : ∀ (m : ℕ) (hm : Fintype.card V = m),
      (stablePsumBasis R m).repr
        (DirectSum.of (fun k ↦ ↥(stableSymmetricSubmodule R k)) (Fintype.card V)
          (SimpleGraph.stableChromaticSymm R D.toSimpleGraphInclusive) m)
        (Nat.Partition.indiscrete m) =
      (SimpleGraph.connectedSpanningSignedCount D.toSimpleGraphInclusive : R) := by
    rintro m rfl
    rw [DirectSum.of_eq_same]
    exact SimpleGraph.stablePsumBasis_repr_stableChromaticSymm_indiscrete R D.toSimpleGraphInclusive
  exact hrepr (n : ℕ) hcard

/-- **Theorem 4 (free-algebra equivalence)** (`\label{20241003q4q4q1qAqM1az}`,
`main.tex:652-656`):
over any commutative $\mathbb{Q}$-algebra $R$ (in particular any field of characteristic $0$), let
$\{D_n\}_{n \in \mathbb{N}_+}$ be a sequence of finite loopless digraphs (`hLoopless`) such that
$|V(D_n)| = n$ (`hcard`) and the underlying undirected graph `(D n).toSimpleGraphInclusive` is
connected (`hconn`). Then sending `FreeAlgebra.ι R n ↦ chromaticNSym R (D n)` defines an
$R$-algebra isomorphism `FreeAlgebra R ℕ+ ≃ₐ[R] NSym R`. -/
noncomputable def chromaticNSymAlgEquiv (R : Type*) [CommRing R] [Algebra ℚ R]
    {V : ℕ+ → Type*} [∀ n, Fintype (V n)] (D : ∀ n, Digraph (V n))
    (hLoopless : ∀ n, (D n).IsLoopless)
    (hconn : ∀ n, (D n).toSimpleGraphInclusive.Connected)
    (hcard : ∀ n, Fintype.card (V n) = (n : ℕ)) :
    FreeAlgebra R ℕ+ ≃ₐ[R] NSym R :=
  NSym.triangularGenAlgEquiv (fun n ↦ chromaticNSym R (D n))
    (fun n ↦ by
      rw [← hcard n]
      exact isHomogeneous_chromaticNSym R (D n))
    (fun n ↦ by
      rw [coeffPsi_singleton_chromaticNSym R (D n) (hLoopless n) n (hcard n)]
      have hne : (SimpleGraph.connectedSpanningSignedCount (D n).toSimpleGraphInclusive : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr
          (SimpleGraph.connectedSpanningSignedCount_ne_zero _ (hconn n))
      simpa using (isUnit_iff_ne_zero.mpr hne).map (algebraMap ℚ R))

@[simp, grind =] theorem chromaticNSymAlgEquiv_apply (R : Type*) [CommRing R] [Algebra ℚ R]
    {V : ℕ+ → Type*} [∀ n, Fintype (V n)] (D : ∀ n, Digraph (V n))
    (hLoopless : ∀ n, (D n).IsLoopless)
    (hconn : ∀ n, (D n).toSimpleGraphInclusive.Connected)
    (hcard : ∀ n, Fintype.card (V n) = (n : ℕ))
    (p : FreeAlgebra R ℕ+) :
    chromaticNSymAlgEquiv R D hLoopless hconn hcard p =
      FreeAlgebra.lift R (fun n ↦ chromaticNSym R (D n)) p := by
  rw [chromaticNSymAlgEquiv, NSym.triangularGenAlgEquiv_apply]

/-- **Theorem 4 (noncommutative algebraic independence)** (`\label{20241003q4q4q1qAqM1az}`,
`main.tex:652-656`): `FreeAlgebra.lift R (fun n ↦ chromaticNSym R (D n))` is injective over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem freeAlgebra_lift_injective_chromaticNSym (R : Type*) [CommRing R] [Algebra ℚ R]
    {V : ℕ+ → Type*} [∀ n, Fintype (V n)] (D : ∀ n, Digraph (V n))
    (hLoopless : ∀ n, (D n).IsLoopless)
    (hconn : ∀ n, (D n).toSimpleGraphInclusive.Connected)
    (hcard : ∀ n, Fintype.card (V n) = (n : ℕ)) :
    Function.Injective (FreeAlgebra.lift R fun n : ℕ+ ↦ chromaticNSym R (D n)) := by
  have heq : FreeAlgebra.lift R (fun n : ℕ+ ↦ chromaticNSym R (D n)) =
      (chromaticNSymAlgEquiv R D hLoopless hconn hcard).toAlgHom :=
    AlgHom.ext fun p ↦ (chromaticNSymAlgEquiv_apply R D hLoopless hconn hcard p).symm
  rw [heq]
  exact (chromaticNSymAlgEquiv R D hLoopless hconn hcard).injective

/-- **Theorem 4 (algebra generation)** (`\label{20241003q4q4q1qAqM1az}`, `main.tex:652-656`):
$\mathrm{NSym}(R) = R\langle \mathbf{X}_{D_1}, \mathbf{X}_{D_2}, \dots \rangle$. -/
theorem adjoin_range_chromaticNSym (R : Type*) [CommRing R] [Algebra ℚ R]
    {V : ℕ+ → Type*} [∀ n, Fintype (V n)] (D : ∀ n, Digraph (V n))
    (hLoopless : ∀ n, (D n).IsLoopless)
    (hconn : ∀ n, (D n).toSimpleGraphInclusive.Connected)
    (hcard : ∀ n, Fintype.card (V n) = (n : ℕ)) :
    Algebra.adjoin R (Set.range fun n : ℕ+ ↦ chromaticNSym R (D n)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift, eq_top_iff]
  intro y _
  obtain ⟨p, rfl⟩ := (chromaticNSymAlgEquiv R D hLoopless hconn hcard).surjective y
  exact ⟨p, (chromaticNSymAlgEquiv_apply R D hLoopless hconn hcard p).symm⟩

end GeneratingSets

section InwardStarExample

/-- **Example 8 (`main.tex:691-694`)**: the inwardly directed star graph $\mathbf{S}_n$ on `Fin n`
with center $0$ and directed arcs $i \to 0$ for all $i \ne 0$. -/
def inwardStarDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.val ≠ 0 ∧ v.val = 0

/-- Decidable adjacency instance for `inwardStarDigraph n`. -/
instance instDecidableRelInwardStarDigraphAdj (n : ℕ) :
    DecidableRel (inwardStarDigraph n).Adj :=
  inferInstanceAs <| DecidableRel fun u v : Fin n ↦ u.val ≠ 0 ∧ v.val = 0

/-- `inwardStarDigraph n` is loopless. -/
theorem inwardStarDigraph_isLoopless (n : ℕ) : (inwardStarDigraph n).IsLoopless := by
  intro v ⟨hv, hv0⟩
  exact hv hv0

/-- The underlying undirected simple graph of `inwardStarDigraph n` is `SimpleGraph.starGraph 0`.
-/
theorem inwardStarDigraph_toSimpleGraphInclusive (n : ℕ) [NeZero n] :
    (inwardStarDigraph n).toSimpleGraphInclusive = SimpleGraph.starGraph (0 : Fin n) := by
  ext u v
  rw [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.starGraph_adj]
  simp only [inwardStarDigraph, Fin.val_eq_zero_iff, ne_eq]
  constructor
  · rintro ⟨hne, ⟨hu, rfl⟩ | ⟨hv, rfl⟩⟩
    · exact ⟨hne, Or.inr rfl⟩
    · exact ⟨hne, Or.inl rfl⟩
  · rintro ⟨hne, rfl | rfl⟩
    · exact ⟨hne, Or.inr ⟨fun h ↦ hne h.symm, rfl⟩⟩
    · exact ⟨hne, Or.inl ⟨fun h ↦ hne h, rfl⟩⟩

/-- For positive `n`, `inwardStarDigraph n` has a connected underlying simple graph. -/
theorem inwardStarDigraph_connected (n : ℕ) [NeZero n] :
    (inwardStarDigraph n).toSimpleGraphInclusive.Connected := by
  rw [inwardStarDigraph_toSimpleGraphInclusive]
  refine ⟨fun u v ↦ ?_⟩
  by_cases hu : u = (0 : Fin n) <;> by_cases hv : v = (0 : Fin n)
  · subst hu hv; exact SimpleGraph.Reachable.refl 0
  · subst hu; exact (SimpleGraph.starGraph_adj.mpr ⟨Ne.symm hv, Or.inl rfl⟩).reachable
  · subst hv; exact (SimpleGraph.starGraph_adj.mpr ⟨hu, Or.inr rfl⟩).reachable
  · exact (SimpleGraph.starGraph_adj.mpr ⟨hu, Or.inr rfl⟩).reachable.trans
      (SimpleGraph.starGraph_adj.mpr ⟨Ne.symm hv, Or.inl rfl⟩).reachable

/-- The reverse-hook composition $(1^{n - i}, i + 1) \vDash (n + 1)$ appearing in Example 8
(`main.tex:697`). -/
def inwardStarHookComp (n i : ℕ) : List ℕ+ :=
  List.replicate (n - i) (1 : ℕ+) ++ [⟨i + 1, Nat.succ_pos i⟩]

@[simp, grind =] theorem inwardStarHookComp_def (n i : ℕ) :
    inwardStarHookComp n i = List.replicate (n - i) (1 : ℕ+) ++ [⟨i + 1, Nat.succ_pos i⟩] :=
  (rfl)

private lemma list_eq_append_last_of_pairwise {α : Type*} {r : α → α → Prop}
    {l rest : List α} {c : α} (hnodup : l.Nodup) (hperm : l.Perm (c :: rest))
    (hp : l.Pairwise r) (hnot : ∀ x ∈ rest, ¬ r c x) :
    ∃ a : List α, l = a ++ [c] ∧ a.Perm rest := by
  have hc_mem : c ∈ l := hperm.symm.subset List.mem_cons_self
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hc_mem
  have hb : b = [] := by
    cases b with
    | nil => rfl
    | cons y ys =>
      exfalso
      have hy_mem : y ∈ a ++ c :: y :: ys := by simp
      have hy_cr : y ∈ c :: rest := hperm.subset hy_mem
      have hne : y ≠ c := by
        have hnd := (List.nodup_append.mp hnodup).2.1
        rw [List.nodup_cons] at hnd
        intro heq
        subst heq
        exact hnd.1 List.mem_cons_self
      have hy_rest : y ∈ rest := (List.mem_cons.mp hy_cr).resolve_left hne
      have hpa := (List.pairwise_append.mp hp).2.1
      rw [List.pairwise_cons] at hpa
      exact hnot y hy_rest (hpa.1 y List.mem_cons_self)
  subst hb
  refine ⟨a, rfl, ?_⟩
  have h0 : (c :: a).Perm (a ++ [c]) := by simpa using (@List.perm_middle α c a []).symm
  exact (h0.trans hperm).cons_inv

/-- **Example 8 formula (`main.tex:694-699`)**: for every $n \ge 0$ and commutative ring $R$,
$$\mathbf{X}_{\mathbf{S}_{n+1}} =
  \sum_{i = 0}^{n} (-1)^i \binom{n}{i} \Psi_{(1^{n - i}, i + 1)}.$$ -/
theorem chromaticNSym_inwardStarDigraph (R : Type*) [CommRing R] (n : ℕ) :
    chromaticNSym R (inwardStarDigraph (n + 1)) =
      ∑ i : Fin (n + 1),
        ((-1 : R) ^ (i : ℕ) * (Nat.choose n (i : ℕ) : R)) •
          PsiBasis (inwardStarHookComp n i.1) := by
  classical
  let D := inwardStarDigraph (n + 1)
  let U : Finset (Fin (n + 1)) := Finset.univ.erase 0
  have hU_card : U.card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have hinj_arc : Function.Injective (fun x : Fin (n + 1) ↦ (x, (0 : Fin (n + 1)))) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have harc_eq : arcFinset D = U.image (fun x : Fin (n + 1) ↦ (x, (0 : Fin (n + 1)))) := by
    ext ⟨u, v⟩
    simp only [mem_arcFinset_iff, inwardStarDigraph, Fin.val_eq_zero_iff, ne_eq,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Prod.mk.injEq, U, D]
    constructor
    · rintro ⟨hu, rfl⟩
      exact ⟨u, hu, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨hx, rfl⟩
  have htd_singleton : ∀ v : Fin (n + 1),
      subsetTotalDegree D {v} = if v = 0 then -(n : ℤ) else 1 := by
    intro v
    rw [subsetTotalDegree_singleton, D.outDegree_eq_card_filter, D.inDegree_eq_card_filter]
    by_cases hv : v = 0
    · subst hv
      have hout : (Finset.univ.filter fun w : Fin (n + 1) ↦ D.Adj 0 w) = ∅ := by
        ext w; simp [D, inwardStarDigraph]
      have hin : (Finset.univ.filter fun u : Fin (n + 1) ↦ D.Adj u 0) = U := by
        ext u; simp [D, inwardStarDigraph, U, Fin.val_eq_zero_iff]
      rw [hout, hin, Finset.card_empty, hU_card, ite_eq_left rfl]
      omega
    · have hout : (Finset.univ.filter fun w : Fin (n + 1) ↦ D.Adj v w) = {0} := by
        ext w; simp [D, inwardStarDigraph, Fin.val_eq_zero_iff, hv]
      have hin : (Finset.univ.filter fun u : Fin (n + 1) ↦ D.Adj u v) = ∅ := by
        ext u; simp [D, inwardStarDigraph, Fin.val_eq_zero_iff, hv]
      rw [hout, hin, Finset.card_singleton, Finset.card_empty, ite_eq_right hv]
      omega
  have htd_sum : ∀ W : Finset (Fin (n + 1)),
      subsetTotalDegree D W = ∑ v ∈ W, subsetTotalDegree D {v} := fun W ↦ by
    rw [subsetTotalDegree_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ (subsetTotalDegree_singleton D v).symm
  have halpha_T : ∀ T ∈ U.powerset,
      alpha D (T.image fun x : Fin (n + 1) ↦ (x, (0 : Fin (n + 1)))) =
        inwardStarHookComp n T.card := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    have h0T : (0 : Fin (n + 1)) ∉ T := fun h0 ↦ (Finset.mem_erase.mp (hT h0)).1 rfl
    let S := T.image fun x : Fin (n + 1) ↦ (x, (0 : Fin (n + 1)))
    let H := spanningSimpleGraph S
    let C₀ : Finset (Fin (n + 1)) := insert 0 T
    have hH_adj : ∀ u v : Fin (n + 1),
        H.Adj u v ↔ (u ∈ T ∧ v = 0) ∨ (v ∈ T ∧ u = 0) := by
      intro u v
      rw [spanningSimpleGraph_adj]
      simp only [S, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨x, hxT, rfl, rfl⟩ | ⟨x, hxT, rfl, rfl⟩, _⟩
        · exact Or.inl ⟨hxT, rfl⟩
        · exact Or.inr ⟨hxT, rfl⟩
      · rintro (⟨huT, rfl⟩ | ⟨hvT, rfl⟩)
        · exact ⟨Or.inl ⟨u, huT, rfl, rfl⟩, fun h ↦ h0T (h ▸ huT)⟩
        · exact ⟨Or.inr ⟨v, hvT, rfl, rfl⟩, fun h ↦ h0T (h.symm ▸ hvT)⟩
    have hreach : ∀ u v : Fin (n + 1),
        H.Reachable u v ↔ (u ∈ C₀ ∧ v ∈ C₀) ∨ u = v := by
      intro u v
      constructor
      · intro ⟨w⟩
        induction w with
        | nil => exact Or.inr rfl
        | @cons a b c hab _ ih =>
          rcases (hH_adj a b).mp hab with ⟨haT, rfl⟩ | ⟨hbT, rfl⟩
          · rcases ih with ⟨_, hcC⟩ | rfl
            · exact Or.inl ⟨Finset.mem_insert_of_mem haT, hcC⟩
            · exact Or.inl ⟨Finset.mem_insert_of_mem haT, Finset.mem_insert_self 0 T⟩
          · rcases ih with ⟨_, hcC⟩ | rfl
            · exact Or.inl ⟨Finset.mem_insert_self 0 T, hcC⟩
            · exact Or.inl ⟨Finset.mem_insert_self 0 T, Finset.mem_insert_of_mem hbT⟩
      · rintro (⟨huC, hvC⟩ | rfl)
        · have hto0 : ∀ x ∈ C₀, H.Reachable x 0 := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · exact SimpleGraph.Reachable.refl 0
            · exact ((hH_adj x 0).mpr (Or.inl ⟨hxT, rfl⟩)).reachable
          exact (hto0 u huC).trans (hto0 v hvC).symm
        · exact SimpleGraph.Reachable.refl u
    have hsupp_zero : (H.connectedComponentMk 0).supp.toFinset = C₀ := by
      ext v
      rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, hreach]
      simp [C₀]
      tauto
    have hsupp_out : ∀ w ∈ U \ T, (H.connectedComponentMk w).supp.toFinset = {w} := by
      intro w hw
      have hwU := (Finset.mem_sdiff.mp hw).1
      have hwT := (Finset.mem_sdiff.mp hw).2
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp hwU).1
      have hwC : w ∉ C₀ := by
        rw [Finset.mem_insert]
        rintro (rfl | hwT')
        · exact hw0 rfl
        · exact hwT hwT'
      ext v
      rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, hreach, Finset.mem_singleton]
      simp [hwC, eq_comm]
    let singletons : Finset (Finset (Fin (n + 1))) := (U \ T).image fun w ↦ {w}
    have hcomp_eq : componentFinsets H = insert C₀ singletons := by
      ext C
      rw [mem_componentFinsets_iff, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨c, hc⟩
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h u =>
          have hCeq : C = (H.connectedComponentMk u).supp.toFinset := by
            ext v; rw [Set.mem_toFinset, ← hc, Finset.mem_coe]
          by_cases huC : u ∈ C₀
          · left
            have hmk : H.connectedComponentMk u = H.connectedComponentMk 0 :=
              SimpleGraph.ConnectedComponent.sound
                ((hreach u 0).mpr (Or.inl ⟨huC, Finset.mem_insert_self 0 T⟩))
            rw [hCeq, hmk, hsupp_zero]
          · right
            have hu0 : u ≠ 0 := fun h ↦ huC (h ▸ Finset.mem_insert_self 0 T)
            have huT : u ∉ T := fun h ↦ huC (Finset.mem_insert_of_mem h)
            have huS : u ∈ U \ T :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩, huT⟩
            refine ⟨u, huS, ?_⟩
            rw [hCeq, hsupp_out u huS]
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨H.connectedComponentMk 0, by rw [← hsupp_zero, Set.coe_toFinset]⟩
        · exact ⟨H.connectedComponentMk w, by rw [← hsupp_out w hw, Set.coe_toFinset]⟩
    have hC0_notMem : C₀ ∉ singletons := by
      simp only [singletons, Finset.mem_image]
      rintro ⟨w, hw, hweq⟩
      have h0w : (0 : Fin (n + 1)) ∈ ({w} : Finset (Fin (n + 1))) :=
        hweq ▸ Finset.mem_insert_self 0 T
      rw [Finset.mem_singleton] at h0w
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1 h0w.symm
    have htd_C0 : subsetTotalDegree D C₀ = (T.card : ℤ) - (n : ℤ) := by
      rw [htd_sum C₀, Finset.sum_insert h0T, htd_singleton 0, ite_eq_left rfl]
      have hsumT : ∑ v ∈ T, subsetTotalDegree D {v} = (T.card : ℤ) := by
        have h1 : ∀ v ∈ T, subsetTotalDegree D {v} = 1 := fun v hv ↦ by
          rw [htd_singleton v, ite_eq_right (fun h : v = 0 ↦ h0T (h ▸ hv))]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsumT]
      ring
    have htd_sing : ∀ A ∈ singletons, subsetTotalDegree D A = 1 := by
      intro A hA
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hA
      rw [htd_singleton w, ite_eq_right (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1]
    have hcard_C0 : C₀.card = T.card + 1 := Finset.card_insert_of_notMem h0T
    have hsing_card : singletons.card = n - T.card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h),
        Finset.card_sdiff_of_subset hT, hU_card]
    let l := @Finset.sort (Finset (Fin (n + 1))) (componentFinsets H) (compLe D)
      (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)
    have hperm_l : l.Perm (C₀ :: singletons.toList) := by
      have hp := @Finset.sort_perm_toList (Finset (Fin (n + 1))) (componentFinsets H) (compLe D)
        (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)
      refine hp.trans ?_
      rw [hcomp_eq]
      exact Finset.toList_insert hC0_notMem
    have hp_l : l.Pairwise (compLe D) :=
      @Finset.pairwise_sort (Finset (Fin (n + 1))) (componentFinsets H) (compLe D)
        (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)
    have hnodup_l : l.Nodup :=
      @Finset.sort_nodup (Finset (Fin (n + 1))) (componentFinsets H) (compLe D)
        (Classical.decRel _) (isTrans_compLe D) (stdAntisymm_compLe D) (stdTotal_compLe D)
    have hnot_after : ∀ A ∈ singletons.toList, ¬ compLe D C₀ A := by
      intro A hA hle
      have hA' : A ∈ singletons := Finset.mem_toList.mp hA
      have hcard_T : T.card < n := by
        have hne : (U \ T).Nonempty := by
          obtain ⟨w, hw, _⟩ := Finset.mem_image.mp hA'
          exact ⟨w, hw⟩
        have hpos : 0 < (U \ T).card := Finset.card_pos.mpr hne
        rw [Finset.card_sdiff_of_subset hT, hU_card] at hpos
        omega
      have hrel : compRel D A C₀ := by
        rw [compRel_def]
        refine Or.inl ?_
        rw [htd_sing A hA', htd_C0]
        omega
      rw [compLe_def] at hle
      have hle' : compLe D A C₀ := by rw [compLe_def]; exact Or.inl hrel
      exact hC0_notMem (compLe_antisymm D (by rw [compLe_def]; exact hle) hle' ▸ hA')
    obtain ⟨a, ha_eq, ha_perm⟩ :=
      list_eq_append_last_of_pairwise hnodup_l hperm_l hp_l hnot_after
    have ha_cards : a.map Finset.card = List.replicate (n - T.card) 1 := by
      refine List.eq_replicate_iff.mpr ⟨?_, fun k hk ↦ ?_⟩
      · rw [List.length_map, ha_perm.length_eq, Finset.length_toList, hsing_card]
      · obtain ⟨A, hAa, rfl⟩ := List.mem_map.mp hk
        have hAs : A ∈ singletons := Finset.mem_toList.mp (ha_perm.subset hAa)
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hAs
        exact Finset.card_singleton w
    have hval_eq : (alpha D S).map PNat.val = (inwardStarHookComp n T.card).map PNat.val := by
      rw [alpha_eq_alphaComp D S, map_val_alphaComp D S]
      change l.map Finset.card = _
      rw [ha_eq, List.map_append, List.map_singleton, ha_cards, hcard_C0]
      simp [inwardStarHookComp_def]
      rfl
    exact List.map_injective_iff.mpr PNat.coe_injective hval_eq
  rw [chromaticNSym_def, harc_eq]
  have hsum_T : (∑ S ∈ (U.image fun x : Fin (n + 1) ↦ (x, (0 : Fin (n + 1)))).powerset,
        ((-1 : R) ^ S.card) • (PsiBasis (alpha D S) : NSym R)) =
      ∑ T ∈ U.powerset,
        ((-1 : R) ^ T.card) • (PsiBasis (inwardStarHookComp n T.card) : NSym R) := by
    refine (Finset.sum_bij (s := U.powerset)
      (t := (U.image fun x : Fin (n + 1) ↦ (x, (0 : Fin (n + 1)))).powerset)
      (fun T _ ↦ T.image fun x : Fin (n + 1) ↦ (x, (0 : Fin (n + 1))))
      (fun T hT ↦ Finset.mem_powerset.mpr
        (Finset.image_subset_image (Finset.mem_powerset.mp hT)))
      (fun T₁ _ T₂ _ h ↦ Finset.image_injective hinj_arc h)
      (fun S hS ↦ by
        rw [Finset.mem_powerset] at hS
        refine ⟨S.image Prod.fst, Finset.mem_powerset.mpr fun u hu ↦ ?_, ?_⟩
        · obtain ⟨⟨a, b⟩, habS, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨x, hxU, hxeq⟩ := Finset.mem_image.mp (hS habS)
          have hax : x = a := (Prod.ext_iff.mp hxeq).1
          exact hax ▸ hxU
        · ext ⟨u, v⟩
          simp only [Finset.mem_image, Prod.exists, Prod.mk.injEq]
          constructor
          · rintro ⟨x, ⟨y, z, hyzS, rfl⟩, rfl, rfl⟩
            obtain ⟨w, _, hweq⟩ := Finset.mem_image.mp (hS hyzS)
            have h0 : (0 : Fin (n + 1)) = z := (Prod.ext_iff.mp hweq).2
            exact h0 ▸ hyzS
          · intro huvS
            obtain ⟨w, _, hweq⟩ := Finset.mem_image.mp (hS huvS)
            have hv0 : (0 : Fin (n + 1)) = v := (Prod.ext_iff.mp hweq).2
            subst hv0
            exact ⟨u, ⟨u, 0, huvS, rfl⟩, rfl, rfl⟩)
      (fun T hT ↦ by
        rw [Finset.card_image_of_injective _ hinj_arc, halpha_T T hT])).symm
  have hbi : U.powerset = (Finset.range (n + 1)).biUnion fun k ↦ U.powersetCard k := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun hTU ↦ ⟨T.card, Nat.lt_succ_of_le ((Finset.card_le_card hTU).trans_eq hU_card),
        hTU, rfl⟩,
      fun ⟨_, _, hTU, _⟩ ↦ hTU⟩
  rw [hsum_T, hbi, Finset.sum_biUnion]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst : ∀ T ∈ U.powersetCard (i : ℕ),
        ((-1 : R) ^ T.card) • (PsiBasis (inwardStarHookComp n T.card) : NSym R) =
          ((-1 : R) ^ (i : ℕ)) • (PsiBasis (inwardStarHookComp n i.1) : NSym R) := by
      intro T hT
      rw [(Finset.mem_powersetCard.mp hT).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hU_card,
      ← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm]
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun T hTa hTb ↦
      hab ((Finset.mem_powersetCard.mp hTa).2.symm.trans (Finset.mem_powersetCard.mp hTb).2)

/-- Projection of Example 8 onto $\Lambda_R$:
$\chi(\mathbf{X}_{\mathbf{S}_{n+1}}) = X_{S_{n+1}}$. -/
theorem inwardStar_projection (R : Type*) [CommRing R] (n : ℕ) :
    NSym.forgetToSym R (chromaticNSym R (inwardStarDigraph (n + 1))) =
      SimpleGraph.chromaticSymm R (SimpleGraph.starGraph (0 : Fin (n + 1))) := by
  rw [forgetToSym_chromaticNSym R _ (inwardStarDigraph_isLoopless (n + 1)),
    inwardStarDigraph_toSimpleGraphInclusive]

/-- Concrete non-vacuous instantiation of Theorem 4 (`chromaticNSymAlgEquiv`) on the family of
inwardly directed star digraphs $\{\mathbf{S}_n\}_{n \in \mathbb{N}_+}$ over $\mathbb{Q}$. -/
noncomputable def inwardStarAlgEquiv : FreeAlgebra ℚ ℕ+ ≃ₐ[ℚ] NSym ℚ :=
  chromaticNSymAlgEquiv ℚ (fun n : ℕ+ ↦ inwardStarDigraph (n : ℕ))
    (fun n ↦ inwardStarDigraph_isLoopless (n : ℕ))
    (fun n ↦ @inwardStarDigraph_connected (n : ℕ) ⟨n.ne_zero⟩)
    (fun n ↦ Fintype.card_fin (n : ℕ))

/-- Instantiation of Theorem 4 (`chromaticNSymAlgEquiv`) on $\{\mathbf{S}_n\}_{n \in \mathbb{N}_+}$
over any field `k` of characteristic `0`. -/
noncomputable def inwardStarAlgEquivField (k : Type*) [Field k] [CharZero k] :
    FreeAlgebra k ℕ+ ≃ₐ[k] NSym k :=
  chromaticNSymAlgEquiv k (fun n : ℕ+ ↦ inwardStarDigraph (n : ℕ))
    (fun n ↦ inwardStarDigraph_isLoopless (n : ℕ))
    (fun n ↦ @inwardStarDigraph_connected (n : ℕ) ⟨n.ne_zero⟩)
    (fun n ↦ Fintype.card_fin (n : ℕ))

end InwardStarExample

end Papers.arxiv_2410_04669
