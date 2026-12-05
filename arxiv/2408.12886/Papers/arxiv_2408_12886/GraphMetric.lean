module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "On Uniform Functions on Configuration Spaces of Large Scale
Interacting Systems", arXiv:2408.12886, https://arxiv.org/abs/2408.12886,
DOI: 10.30757/ALEA.v23-25. Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2408_12886.Basic

/-!
# Graph Metric Balls, Subset Diameter, and Vertex Locality

Metric balls $B(x, R)$, finite-set diameters $\mathrm{diam}(\Lambda)$, local-finiteness
compactness bounds, and the characterization of local functions via locality at vertices
(Lemma `lem: equivalent`), following Section 2 of Bannai and Sasada, *On Uniform Functions on
Configuration Spaces of Large Scale Interacting Systems*.

## Main declarations

- `Papers.arxiv_2408_12886.IsConnectedLocallyFinite`: connected and locally finite symmetric
  digraphs $(X, E)$.
- `Papers.arxiv_2408_12886.ball`, `Papers.arxiv_2408_12886.ball_finite`,
  `Papers.arxiv_2408_12886.setEdiam`, `Papers.arxiv_2408_12886.setDiam`: graph metric balls
  $B(x, R)$ and finite-subset diameters $\mathrm{diam}(\Lambda)$.
- `Papers.arxiv_2408_12886.IsLocalAtWithRadius`, `Papers.arxiv_2408_12886.IsLocalAt`,
  `Papers.arxiv_2408_12886.isLocal_iff_forall_isLocalAt`: locality at a vertex and
  Lemma `lem: equivalent`.

## Source correspondence

All references are to `_UniformFunctions_v1.6.tex`
(`arXiv:2408.12886`, Section 2):
- Section 2 graph hypotheses and metric definitions (`B(x, R)`, `\mathrm{diam}(\Lambda)`):
  `IsConnectedLocallyFinite`, `ball`, `ball_finite`, `setEdiam`, `setDiam`.
- `\label{lem: equivalent}`: `IsLocalAt`, `isLocal_iff_isLocalAt`,
  `isLocal_iff_forall_isLocalAt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12886

open Finset Function Set

section GraphMetric

variable {X : Type*}

/-- A symmetric digraph $(X, E)$ is connected and locally finite if it is symmetric, strongly
connected (equivalently connected for symmetric digraphs), and locally finite. -/
def IsConnectedLocallyFinite (D : Digraph X) : Prop :=
  D.IsSymmetric ∧ D.IsStronglyConnected ∧ D.IsLocallyFinite

/-- Definitional unfolding of `IsConnectedLocallyFinite`. -/
lemma isConnectedLocallyFinite_def (D : Digraph X) :
    IsConnectedLocallyFinite D = (D.IsSymmetric ∧ D.IsStronglyConnected ∧ D.IsLocallyFinite) := rfl

theorem IsConnectedLocallyFinite.isSymmetric {D : Digraph X} (h : IsConnectedLocallyFinite D) :
    D.IsSymmetric := h.1

theorem IsConnectedLocallyFinite.isStronglyConnected {D : Digraph X}
    (h : IsConnectedLocallyFinite D) : D.IsStronglyConnected := h.2.1

theorem IsConnectedLocallyFinite.isLocallyFinite {D : Digraph X}
    (h : IsConnectedLocallyFinite D) : D.IsLocallyFinite := h.2.2

/-- In a symmetric digraph, extended directed distance is symmetric. -/
theorem edist_symm_of_isSymmetric {D : Digraph X} (hsym : D.IsSymmetric) (x y : X) :
    D.edist x y = D.edist y x := by
  have hrev : D.reverse = D := Digraph.isSymmetric_iff_reverse_eq.mp hsym
  have := Digraph.edist_reverse D x y
  rwa [hrev] at this

/-- In a symmetric digraph, `ℕ`-valued graph distance is symmetric. -/
theorem dist_symm_of_isSymmetric {D : Digraph X} (hsym : D.IsSymmetric) (x y : X) :
    D.dist x y = D.dist y x := by
  simp only [Digraph.dist_def, edist_symm_of_isSymmetric hsym]

/-- The open graph ball $B(x, R) = \{y \in X \mid d_X(x, y) < R\}$ for real radius $R$. -/
def ball (D : Digraph X) (x : X) (R : ℝ) : Set X :=
  {y | ∃ n : ℕ, D.edist x y = n ∧ (n : ℝ) < R}

/-- Definitional unfolding of `ball`. -/
lemma ball_def (D : Digraph X) (x : X) (R : ℝ) :
    ball D x R = {y | ∃ n : ℕ, D.edist x y = n ∧ (n : ℝ) < R} := rfl

@[simp, grind =]
theorem mem_ball_iff {D : Digraph X} {x y : X} {R : ℝ} :
    y ∈ ball D x R ↔ ∃ n : ℕ, D.edist x y = n ∧ (n : ℝ) < R := .rfl

/-- In a strongly connected digraph, membership in $B(x, R)$ is simply `(D.dist x y : ℝ) < R`. -/
theorem mem_ball_iff_dist {D : Digraph X} (hconn : D.IsStronglyConnected) {x y : X} {R : ℝ} :
    y ∈ ball D x R ↔ (D.dist x y : ℝ) < R := by
  constructor
  · rintro ⟨n, hn, hlt⟩
    have hdist : D.dist x y = n := by
      rw [Digraph.dist_def, hn]
      simp
    rwa [hdist]
  · intro hlt
    exact ⟨D.dist x y, (hconn.natCast_dist_eq_edist x y).symm, hlt⟩

theorem mem_ball_comm {D : Digraph X} (hsym : D.IsSymmetric) {x y : X} {R : ℝ} :
    y ∈ ball D x R ↔ x ∈ ball D y R := by
  simp only [mem_ball_iff, edist_symm_of_isSymmetric hsym]

theorem mem_ball_self {D : Digraph X} {x : X} {R : ℝ} (hR : 0 < R) : x ∈ ball D x R :=
  ⟨0, by simp, by simpa using hR⟩

theorem ball_mono {D : Digraph X} {x : X} {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    ball D x R₁ ⊆ ball D x R₂ := by
  rintro y ⟨n, hn, hlt⟩
  exact ⟨n, hn, lt_of_lt_of_le hlt h⟩

/-- Closed `ℕ`-radius ball `{y | D.edist x y ≤ k}` in a digraph. -/
def closedNatBall (D : Digraph X) (x : X) (k : ℕ) : Set X :=
  {y | D.edist x y ≤ k}

theorem closedNatBall_zero (D : Digraph X) (x : X) : closedNatBall D x 0 = {x} := by
  ext y
  simp [closedNatBall, nonpos_iff_eq_zero, eq_comm]

theorem closedNatBall_succ (D : Digraph X) (x : X) (k : ℕ) :
    closedNatBall D x (k + 1) =
      closedNatBall D x k ∪ ⋃ u ∈ closedNatBall D x k, D.outNeighborSet u := by
  ext y
  simp only [closedNatBall, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
    Digraph.mem_outNeighborSet_iff, exists_prop]
  constructor
  · intro hle
    obtain ⟨p, hp⟩ := Digraph.edist_le_iff_exists_arrowWalk.mp hle
    cases p with
    | nil =>
      left
      simp
    | @cons u _ q e =>
      right
      refine ⟨u, ?_, e.down⟩
      have hq : TauCeti.ArrowWalk.length q ≤ k := by
        have : TauCeti.ArrowWalk.length q + 1 ≤ k + 1 := hp
        omega
      exact (Digraph.edist_le_length q).trans (Nat.cast_le.mpr hq)
  · rintro (h | ⟨u, hu, hadj⟩)
    · exact h.trans (Nat.cast_le.mpr (Nat.le_succ k))
    · calc
        D.edist x y ≤ D.edist x u + D.edist u y := D.edist_triangle x u y
        _ ≤ (k : ℕ∞) + 1 := add_le_add hu (Digraph.edist_le_of_adj hadj)
        _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast

/-- In a locally finite digraph, every closed `ℕ`-radius ball is finite. -/
theorem closedNatBall_finite {D : Digraph X} (hlf : D.IsLocallyFinite) (x : X) (k : ℕ) :
    (closedNatBall D x k).Finite := by
  induction k with
  | zero =>
    rw [closedNatBall_zero]
    exact Set.finite_singleton x
  | succ k ih =>
    rw [closedNatBall_succ]
    exact ih.union (ih.biUnion fun u _ ↦ hlf.outNeighborSet_finite u)

/-- In a locally finite digraph, every open ball $B(x, R)$ is finite. -/
theorem ball_finite {D : Digraph X} (hlf : D.IsLocallyFinite) (x : X) (R : ℝ) :
    (ball D x R).Finite := by
  let N : ℕ := Nat.ceil R
  have hN : R ≤ (N : ℝ) := Nat.le_ceil R
  refine (closedNatBall_finite hlf x N).subset ?_
  rintro y ⟨n, hn, hlt⟩
  change D.edist x y ≤ (N : ℕ∞)
  rw [hn]
  exact Nat.cast_le.mpr (Nat.le_of_lt (Nat.cast_lt (α := ℝ).mp (lt_of_lt_of_le hlt hN)))

/-- The diameter $\mathrm{diam}(\Lambda) = \sup_{x, y \in \Lambda} d_X(x, y)$ of a finite subset
$\Lambda \subset X$ in a digraph, valued in $\mathbb{N}_\infty$ (taking `0` when $|\Lambda| \le 1$).
-/
noncomputable def setEdiam (D : Digraph X) (Λ : Finset X) : ℕ∞ :=
  Λ.sup fun x ↦ Λ.sup fun y ↦ D.edist x y

/-- Definitional unfolding of `setEdiam`. -/
lemma setEdiam_def (D : Digraph X) (Λ : Finset X) :
    setEdiam D Λ = Λ.sup fun x ↦ Λ.sup fun y ↦ D.edist x y := rfl

theorem setEdiam_le_iff {D : Digraph X} {Λ : Finset X} {k : ℕ∞} :
    setEdiam D Λ ≤ k ↔ ∀ x ∈ Λ, ∀ y ∈ Λ, D.edist x y ≤ k := by
  simp only [setEdiam_def, Finset.sup_le_iff]

@[simp]
theorem setEdiam_empty (D : Digraph X) : setEdiam D ∅ = 0 := by
  simp [setEdiam_def]

@[simp]
theorem setEdiam_singleton (D : Digraph X) (x : X) : setEdiam D {x} = 0 := by
  simp [setEdiam_def]

theorem setEdiam_mono {D : Digraph X} {Λ₁ Λ₂ : Finset X} (h : Λ₁ ⊆ Λ₂) :
    setEdiam D Λ₁ ≤ setEdiam D Λ₂ := by
  rw [setEdiam_le_iff]
  intro x hx y hy
  exact setEdiam_le_iff.mp le_rfl x (h hx) y (h hy)

/-- The `ℕ`-valued diameter $\mathrm{diam}(\Lambda) = \max_{x, y \in \Lambda} d_X(x, y)$ of a
finite subset $\Lambda \subset X$ (matching the paper's convention on connected digraphs). -/
noncomputable def setDiam (D : Digraph X) (Λ : Finset X) : ℕ :=
  (setEdiam D Λ).toNat

/-- Definitional unfolding of `setDiam`. -/
lemma setDiam_def (D : Digraph X) (Λ : Finset X) : setDiam D Λ = (setEdiam D Λ).toNat := rfl

theorem setEdiam_ne_top_of_isStronglyConnected {D : Digraph X} (hconn : D.IsStronglyConnected)
    (Λ : Finset X) : setEdiam D Λ ≠ ⊤ := by
  classical
  have hle : setEdiam D Λ ≤ ((Λ.sup fun x ↦ Λ.sup fun y ↦ D.dist x y : ℕ) : ℕ∞) := by
    rw [setEdiam_le_iff]
    intro x hx y hy
    rw [← hconn.natCast_dist_eq_edist x y]
    exact Nat.cast_le.mpr (le_trans (Finset.le_sup (f := fun y ↦ D.dist x y) hy)
      (Finset.le_sup (f := fun x ↦ Λ.sup fun y ↦ D.dist x y) hx))
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

theorem natCast_setDiam_eq_setEdiam {D : Digraph X} (hconn : D.IsStronglyConnected)
    (Λ : Finset X) : (setDiam D Λ : ℕ∞) = setEdiam D Λ :=
  ENat.natCast_toNat (setEdiam_ne_top_of_isStronglyConnected hconn Λ)

theorem setDiam_le_iff {D : Digraph X} (hconn : D.IsStronglyConnected) {Λ : Finset X} {k : ℕ} :
    setDiam D Λ ≤ k ↔ ∀ x ∈ Λ, ∀ y ∈ Λ, D.dist x y ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_setDiam_eq_setEdiam hconn, setEdiam_le_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [← hconn.natCast_dist_eq_edist x y, Nat.cast_le]

theorem setDiam_le_real_iff {D : Digraph X} (hconn : D.IsStronglyConnected) {Λ : Finset X}
    {R : ℝ} (hR : 0 ≤ R) :
    (setDiam D Λ : ℝ) ≤ R ↔ ∀ x ∈ Λ, ∀ y ∈ Λ, (D.dist x y : ℝ) ≤ R := by
  constructor
  · intro h x hx y hy
    have hxy : D.dist x y ≤ setDiam D Λ := (setDiam_le_iff hconn).mp le_rfl x hx y hy
    exact le_trans (Nat.cast_le.mpr hxy) h
  · intro h
    by_cases hne : Λ.Nonempty
    · have hmax : ∃ x ∈ Λ, ∃ y ∈ Λ, D.dist x y = setDiam D Λ := by
        obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image Λ (fun x ↦ Λ.sup fun y ↦ D.dist x y) hne
        obtain ⟨y, hy, hymax⟩ := Finset.exists_max_image Λ (fun y ↦ D.dist x y) hne
        refine ⟨x, hx, y, hy, le_antisymm ?_ ?_⟩
        · exact (setDiam_le_iff hconn).mp le_rfl x hx y hy
        · rw [setDiam_le_iff hconn]
          intro u hu v hv
          calc
            D.dist u v ≤ Λ.sup (fun w ↦ D.dist u w) := Finset.le_sup hv
            _ ≤ Λ.sup (fun w ↦ D.dist x w) := hxmax u hu
            _ ≤ D.dist x y := Finset.sup_le fun w hw ↦ hymax w hw
      obtain ⟨x, hx, y, hy, hxy⟩ := hmax
      rw [← hxy]
      exact h x hx y hy
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simpa [setDiam_def] using hR

/-- A function $f : S^X \to \mathbb{R}$ is local at $x \in X$ with radius $R > 0$ if
$f \in C(S^{B(x, R)})$. -/
def IsLocalAtWithRadius {S : Type*} (D : Digraph X) (x : X) (R : ℝ)
    (f : Config S X → ℝ) : Prop :=
  0 < R ∧ IsLocalOn (ball D x R) f

/-- A function $f : S^X \to \mathbb{R}$ is local at $x \in X$ if it is local at $x$ for some
radius $R > 0$. -/
def IsLocalAt {S : Type*} (D : Digraph X) (x : X) (f : Config S X → ℝ) : Prop :=
  ∃ R : ℝ, IsLocalAtWithRadius D x R f

/-- Lemma `lem: equivalent`: On a connected locally finite symmetric digraph, a function
$f : S^X \to \mathbb{R}$ is local iff it is local at every $x \in X$ (and when $X$ is nonempty,
iff it is local at some $x \in X$). -/
theorem isLocal_iff_isLocalAt {S : Type*} {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (x : X) {f : Config S X → ℝ} :
    IsLocal f ↔ IsLocalAt D x f := by
  constructor
  · rintro ⟨Λ, hΛ⟩
    let M : ℕ := Λ.sup fun y ↦ D.dist x y
    refine ⟨(M : ℝ) + 1, by positivity, hΛ.mono ?_⟩
    intro y hy
    rw [mem_ball_iff_dist hD.isStronglyConnected]
    have hle : D.dist x y ≤ M := Finset.le_sup (f := fun y ↦ D.dist x y) hy
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) (lt_add_one (M : ℝ))
  · rintro ⟨R, _, hR⟩
    have hfin := ball_finite hD.isLocallyFinite x R
    refine ⟨hfin.toFinset, ?_⟩
    simpa [Set.Finite.coe_toFinset] using hR

theorem isLocal_iff_forall_isLocalAt {S : Type*} {D : Digraph X}
    (hD : IsConnectedLocallyFinite D) {f : Config S X → ℝ} :
    IsLocal f ↔ ∀ x : X, IsLocalAt D x f := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · refine ⟨fun _ x ↦ hE.elim x, fun _ ↦ ⟨∅, fun η η' _ ↦ ?_⟩⟩
    exact congrArg f (funext fun x ↦ hE.elim x)
  · obtain ⟨x⟩ := hNE
    refine ⟨fun h y ↦ (isLocal_iff_isLocalAt hD y).mp h, fun h ↦ ?_⟩
    exact (isLocal_iff_isLocalAt hD x).mpr (h x)

/-- In a locally finite symmetric digraph, for any nonempty finite set $\Lambda_0$ and radius
$k \in \mathbb{N}$, the set of finite subsets $\Lambda$ with $\Lambda_0 \subseteq \Lambda$ and
$\mathrm{diam}(\Lambda) \le k$ is finite. -/
theorem finite_finsets_containing_of_setEdiam_le {D : Digraph X}
    (hlf : D.IsLocallyFinite) {Λ₀ : Finset X} (hne : Λ₀.Nonempty) (k : ℕ) :
    {Λ : Finset X | Λ₀ ⊆ Λ ∧ setEdiam D Λ ≤ k}.Finite := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hball : (closedNatBall D x₀ k).Finite := closedNatBall_finite hlf x₀ k
  refine (hball.toFinset.powerset.finite_toSet).subset ?_
  intro Λ ⟨hsub, hdiam⟩
  simp only [Finset.mem_coe, Finset.mem_powerset]
  intro y hy
  rw [Set.Finite.mem_toFinset]
  exact setEdiam_le_iff.mp hdiam x₀ (hsub hx₀) y hy

/-- In a connected locally finite symmetric digraph, for any finite set $A$ and radius $R$, the
set of vertices $x$ whose ball $B(x, R)$ intersects $A$ is finite. -/
theorem finite_centers_ball_inter_nonempty {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (A : Finset X) (R : ℝ) :
    {x : X | (ball D x R ∩ (A : Set X)).Nonempty}.Finite := by
  have hsub : {x : X | (ball D x R ∩ (A : Set X)).Nonempty} ⊆ ⋃ a ∈ A, ball D a R := by
    rintro x ⟨a, hax, haA⟩
    rw [Set.mem_iUnion₂]
    exact ⟨a, haA, (mem_ball_comm hD.isSymmetric).mp hax⟩
  exact (A.finite_toSet.biUnion fun a _ ↦ ball_finite hD.isLocallyFinite a R).subset hsub

end GraphMetric

end Papers.arxiv_2408_12886
