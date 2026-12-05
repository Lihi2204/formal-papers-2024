module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyes Aberaouze, Mohamed Boucetta,
   "Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left
   invariant Lorentzian metric", arXiv:2402.16381, https://arxiv.org/abs/2402.16381. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16381.HarmonicA3

/-!
# Harmonic Curvature for `{n, a3, α}` (`a ≠ α`): Jacobi System and Reduction

Second part of Section 6 (and Appendix 7.7) of Aberaouze–Boucetta (`arXiv:2402.16381v1`):
Proposition `\ref{Jacobia3}` characterizing the Jacobi identity for `\eqref{b3abis}` via the
Jacobi system `\eqref{jacobi}`, its reduction when `X ≠ 0`, and a 4-dimensional counterexample
showing necessity of `C = 0 ∨ U ∈ ℝ • X` in the converse of the reduction.

## Main declarations

- `wedgeEnd`, `IsA3JacobiSystem`, `jacobi_a3_iff`: Proposition `\ref{Jacobia3}` characterizing the
  Jacobi identity for `\eqref{b3abis}` (`main.tex:1747-1762, 2805-2922`).
- `jacobi_a3_system_of_relations_iff`, `jacobi_a3_system_iff`,
  `counterexample_jacobi_a3_system_literal`: reduction of `\eqref{jacobi}` for `X ≠ 0`
  (`main.tex:1767-1805`) and 4D counterexample showing necessity of collinearity or `C = 0`.

## Source correspondence

- `main.tex:1747-1762`, `main.tex:2805-2922`: `jacobi_a3_iff`.
- `main.tex:1767-1805`: `jacobi_a3_system_of_relations_iff`, `jacobi_a3_system_iff`,
  `counterexample_jacobi_a3_system_literal`.

## Formalization Notes

1. `main.tex:1767-1772` (unnumbered Proposition reducing `\eqref{jacobi}`): in the converse
   direction, restricting `B[u, v] = ...` to `u, v ∈ X^⊥` retains `-⟨T, v⟩ C u + ⟨T, u⟩ C v`, which
   vanishes if and only if `(⟨U, U⟩ ⟨X, X⟩ - ⟨X, U⟩^2) • C = 0` (i.e. `C = 0` or `U ∈ ℝ • X`).
   Witnessed false without this condition on `aff(1) × ℝ^2`
   (`counterexample_jacobi_a3_system_literal`) and repaired in `jacobi_a3_system_iff`
   (Theorem `\ref{mainbisa3}` itself is unaffected because `(L, [·, ·])` is already a Lie algebra).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16381

/-! ### 3. Jacobi Identity Characterizations (`\ref{Jacobia3}` and L1767) -/

section JacobiA3

private theorem lie_comm_neg {L : Type*} [LieRing L] (x y : L) : ⁅x, y⁆ = -⁅y, x⁆ :=
  (lie_skew x y).symm

/-- Skew-symmetric rank-two wedge endomorphism `(u ∧ v)(w) = gH u w • v - gH v w • u` on `(H, gH)`
(`main.tex:1760`). -/
def wedgeEnd {H : Type*} [AddCommGroup H] [Module ℝ H] (gH : LinearMap.BilinForm ℝ H)
    (u v : H) : H →ₗ[ℝ] H :=
  (LinearMap.toSpanSingleton ℝ H v).comp (gH u) - (LinearMap.toSpanSingleton ℝ H u).comp (gH v)

theorem wedgeEnd_def {H : Type*} [AddCommGroup H] [Module ℝ H] (gH : LinearMap.BilinForm ℝ H)
    (u v : H) : wedgeEnd gH u v =
      (LinearMap.toSpanSingleton ℝ H v).comp (gH u) -
        (LinearMap.toSpanSingleton ℝ H u).comp (gH v) := by rfl

@[simp, grind =] theorem wedgeEnd_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (gH : LinearMap.BilinForm ℝ H) (u v w : H) :
    wedgeEnd gH u v w = gH u w • v - gH v w • u := by rfl

/-- The Jacobi system `\eqref{jacobi}` (`main.tex:1748-1760`) on a metric Lie algebra `(H, gH)`. -/
def IsA3JacobiSystem {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    (gH : LinearMap.BilinForm ℝ H) (hndH : gH.Nondegenerate) (x z : ℝ) (X Y T U : H)
    (A B C : H →ₗ[ℝ] H) : Prop :=
  A.comp B - B.comp A = x • A ∧
  A.comp C - C.comp A = 0 ∧
  B.comp C - C.comp B = z • A - (1 / 2 * x) • C ∧
  adJ gH hndH X = 0 ∧
  adJ gH hndH U = wedgeEnd gH U X ∧
  A X = 0 ∧ C X = 0 ∧ A T = 0 ∧ A U = 0 ∧
  (2 * z) • X + (1 / 2 * x) • U + C Y - B U = 0 ∧
  x • X + B X - A Y = 0 ∧
  C T = (1 / 2 * x) • X ∧
  (∀ u v : H, A ⁅u, v⁆ = ⁅u, A v⁆ + ⁅A u, v⁆ - gH X v • A u + gH X u • A v) ∧
  (∀ u v : H, B ⁅u, v⁆ = ⁅u, B v⁆ + ⁅B u, v⁆ - gH Y v • A u + gH X v • B u - gH T v • C u +
      gH Y u • A v - gH X u • B v + gH T u • C v) ∧
  (∀ u v : H, C ⁅u, v⁆ = ⁅u, C v⁆ + ⁅C u, v⁆ - gH U v • A u + gH U u • A v)

theorem isA3JacobiSystem_def {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    (gH : LinearMap.BilinForm ℝ H) (hndH : gH.Nondegenerate) (x z : ℝ) (X Y T U : H)
    (A B C : H →ₗ[ℝ] H) :
    IsA3JacobiSystem gH hndH x z X Y T U A B C ↔
      A.comp B - B.comp A = x • A ∧ A.comp C - C.comp A = 0 ∧
      B.comp C - C.comp B = z • A - (1 / 2 * x) • C ∧
      adJ gH hndH X = 0 ∧ adJ gH hndH U = wedgeEnd gH U X ∧
      A X = 0 ∧ C X = 0 ∧ A T = 0 ∧ A U = 0 ∧
      (2 * z) • X + (1 / 2 * x) • U + C Y - B U = 0 ∧
      x • X + B X - A Y = 0 ∧ C T = (1 / 2 * x) • X ∧
      (∀ u v : H, A ⁅u, v⁆ = ⁅u, A v⁆ + ⁅A u, v⁆ - gH X v • A u + gH X u • A v) ∧
      (∀ u v : H, B ⁅u, v⁆ = ⁅u, B v⁆ + ⁅B u, v⁆ - gH Y v • A u + gH X v • B u - gH T v • C u +
          gH Y u • A v - gH X u • B v + gH T u • C v) ∧
      (∀ u v : H, C ⁅u, v⁆ = ⁅u, C v⁆ + ⁅C u, v⁆ - gH U v • A u + gH U u • A v) := by rfl

@[simp, grind =] theorem isA3JacobiSystem_iff {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    [FiniteDimensional ℝ H] (gH : LinearMap.BilinForm ℝ H) (hndH : gH.Nondegenerate)
    (x z : ℝ) (X Y T U : H) (A B C : H →ₗ[ℝ] H) :
    IsA3JacobiSystem gH hndH x z X Y T U A B C ↔
      A.comp B - B.comp A = x • A ∧ A.comp C - C.comp A = 0 ∧
      B.comp C - C.comp B = z • A - (1 / 2 * x) • C ∧
      adJ gH hndH X = 0 ∧ adJ gH hndH U = wedgeEnd gH U X ∧
      A X = 0 ∧ C X = 0 ∧ A T = 0 ∧ A U = 0 ∧
      (2 * z) • X + (1 / 2 * x) • U + C Y - B U = 0 ∧
      x • X + B X - A Y = 0 ∧ C T = (1 / 2 * x) • X ∧
      (∀ u v : H, A ⁅u, v⁆ = ⁅u, A v⁆ + ⁅A u, v⁆ - gH X v • A u + gH X u • A v) ∧
      (∀ u v : H, B ⁅u, v⁆ = ⁅u, B v⁆ + ⁅B u, v⁆ - gH Y v • A u + gH X v • B u - gH T v • C u +
          gH Y u • A v - gH X u • B v + gH T u • C v) ∧
      (∀ u v : H, C ⁅u, v⁆ = ⁅u, C v⁆ + ⁅C u, v⁆ - gH U v • A u + gH U u • A v) := by rfl

private theorem a3_decomp_eq_zero_iff {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup H] [Module ℝ H] {gH : LinearMap.BilinForm ℝ H} (hgH : IsEuclideanBilin gH)
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (ιH : H →ₗ[ℝ] V)
    (hiso : ∀ u v : H, g (ιH u) (ιH v) = gH u v) {e f₀ eb : V}
    (horth : ∀ u : H, g (ιH u) e = 0 ∧ g (ιH u) f₀ = 0 ∧ g (ιH u) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1) {ce cf ceb : ℝ} {w : H} :
    ce • e + cf • f₀ + ceb • eb + ιH w = 0 ↔ ce = 0 ∧ cf = 0 ∧ ceb = 0 ∧ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp⟩
  have hebe : g eb e = 1 := (hg.eq eb e).trans heeb
  have hf₀e : g f₀ e = 0 := (hg.eq f₀ e).trans hef₀
  have hf₀eb : g f₀ eb = 0 := (hg.eq f₀ eb).trans hebf₀
  have hce : ce = 0 := by
    have hp := congrArg (fun z ↦ g z eb) h
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, heeb, hf₀eb, heb, (horth w).2.2] at hp; linarith
  have hcf : cf = 0 := by
    have hp := congrArg (fun z ↦ g z f₀) h
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, hef₀, hf₀f₀, hebf₀, (horth w).2.1] at hp; linarith
  have hceb : ceb = 0 := by
    have hp := congrArg (fun z ↦ g z e) h
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, hee, hf₀e, hebe, (horth w).1] at hp; linarith
  have hw0 : ιH w = 0 := by simpa [hce, hcf, hceb] using h
  exact ⟨hce, hcf, hceb, hgH.eq_zero_iff.mp (by rw [← hiso, hw0]; simp)⟩

private def altJacobi {V : Type*} [AddCommGroup V] [Module ℝ V] (br : V →ₗ[ℝ] V →ₗ[ℝ] V)
    (p q r : V) : V :=
  br p (br q r) + br q (br r p) + br r (br p q)

private theorem alternating_jacobi_span_iff {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup H] [Module ℝ H] (br : V →ₗ[ℝ] V →ₗ[ℝ] V) (hbr_self : ∀ p : V, br p p = 0)
    (ιH : H →ₗ[ℝ] V) {e f₀ eb : V}
    (htop : LinearMap.range ιH ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤) :
    (∀ p q r : V, altJacobi br p q r = 0) ↔
      (∀ u v w : H, altJacobi br (ιH u) (ιH v) (ιH w) = 0) ∧ altJacobi br e eb f₀ = 0 ∧
      (∀ u : H, altJacobi br e eb (ιH u) = 0) ∧ (∀ u : H, altJacobi br e f₀ (ιH u) = 0) ∧
      (∀ u : H, altJacobi br f₀ eb (ιH u) = 0) ∧
      (∀ u v : H, altJacobi br e (ιH u) (ιH v) = 0) ∧
      (∀ u v : H, altJacobi br eb (ιH u) (ιH v) = 0) ∧
      (∀ u v : H, altJacobi br f₀ (ιH u) (ιH v) = 0) := by
  have hskew : ∀ p q : V, br q p = -br p q := fun p q ↦ by
    have h := hbr_self (p + q)
    simp only [map_add, LinearMap.add_apply, hbr_self, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have J_cyc : ∀ p q r : V, altJacobi br p q r = altJacobi br q r p := fun p q r ↦ by
    dsimp only [altJacobi]; abel
  have J_swap12 : ∀ p q r : V, altJacobi br q p r = -altJacobi br p q r := fun p q r ↦ by
    dsimp only [altJacobi]; rw [hskew r p, hskew r q, hskew p q]; simp only [map_neg]; abel
  have J_swap23 : ∀ p q r : V, altJacobi br p r q = -altJacobi br p q r := fun p q r ↦ by
    rw [J_cyc p r q, J_swap12 q r p, ← J_cyc p q r]
  have J_self12 : ∀ p r : V, altJacobi br p p r = 0 := fun p r ↦ by
    dsimp only [altJacobi]; rw [hbr_self, map_zero, add_zero, hskew p r, map_neg, add_neg_cancel]
  have J_self23 : ∀ p r : V, altJacobi br r p p = 0 := fun p r ↦ (J_cyc r p p).trans (J_self12 p r)
  have J_self13 : ∀ p r : V, altJacobi br p r p = 0 := fun p r ↦ (J_cyc p r p).trans (J_self23 p r)
  refine ⟨fun h ↦ ⟨fun u v w ↦ h _ _ _, h _ _ _, fun u ↦ h _ _ _, fun u ↦ h _ _ _,
    fun u ↦ h _ _ _, fun u v ↦ h _ _ _, fun u v ↦ h _ _ _, fun u v ↦ h _ _ _⟩, ?_⟩
  rintro ⟨hH, hl, heeb, heef, hfeb, heH, hebH, hfH⟩
  let F : Set V := {e, f₀, eb}
  have h1 : ∀ p ∈ F, ∀ u v : H, altJacobi br p (ιH u) (ιH v) = 0 := by
    intro p hp u v; simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp <;> rw [hp]
    exacts [heH u v, hfH u v, hebH u v]
  have h2 : ∀ p ∈ F, ∀ q ∈ F, ∀ u : H, altJacobi br p q (ιH u) = 0 := by
    intro p hp q hq u; simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;> rw [hp, hq]
    · exact J_self12 _ _
    · exact heef u
    · exact heeb u
    · rw [J_swap12, heef u, neg_zero]
    · exact J_self12 _ _
    · exact hfeb u
    · rw [J_swap12, heeb u, neg_zero]
    · rw [J_swap12, hfeb u, neg_zero]
    · exact J_self12 _ _
  have h3 : ∀ p ∈ F, ∀ q ∈ F, ∀ r ∈ F, altJacobi br p q r = 0 := by
    intro p hp q hq r hr; simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq hr
    rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;> rcases hr with hr | hr | hr <;>
      rw [hp, hq, hr] <;>
      try { exact J_self12 _ _ } <;> try { exact J_self13 _ _ } <;> try { exact J_self23 _ _ }
    · rw [J_swap23, hl, neg_zero]
    · exact hl
    · rw [J_swap12, J_swap23, hl, neg_zero, neg_zero]
    · rw [J_cyc, J_swap12, hl, neg_zero]
    · rw [J_swap12, hl, neg_zero]
    · rw [J_cyc, J_cyc, hl]
  let S : Set V := Set.range ιH ∪ F
  have hS : Submodule.span ℝ S = ⊤ := by
    have hrng : Submodule.span ℝ (Set.range ιH) = LinearMap.range ιH := by
      rw [← Submodule.map_top ιH, ← Submodule.span_univ, Submodule.map_span, Set.image_univ]
    rw [Submodule.span_union, hrng, htop]
  have hgen : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, altJacobi br p q r = 0 := by
    rintro p (⟨u, rfl⟩ | hp) q (⟨v, rfl⟩ | hq) r (⟨w, rfl⟩ | hr)
    · exact hH u v w
    · rw [J_cyc, J_cyc]; exact h1 r hr u v
    · rw [J_cyc]; exact h1 q hq w u
    · rw [J_cyc]; exact h2 q hq r hr u
    · exact h1 p hp v w
    · rw [J_swap23, h2 p hp r hr v, neg_zero]
    · exact h2 p hp q hq w
    · exact h3 p hp q hq r hr
  have hind : ∀ {q r : V}, (∀ x ∈ S, altJacobi br x q r = 0) → ∀ p : V, altJacobi br p q r = 0 :=
    fun {q r} hx0 p ↦ by
      let jLin : V →ₗ[ℝ] V :=
        LinearMap.flip br (br q r) + (br q).comp (br r) + (br r).comp (LinearMap.flip br q)
      have hle : Submodule.span ℝ S ≤ LinearMap.ker jLin :=
        Submodule.span_le.mpr fun x hx ↦ hx0 x hx
      exact hle (hS ▸ Submodule.mem_top : p ∈ Submodule.span ℝ S)
  have h3' : ∀ p ∈ S, ∀ q ∈ S, ∀ r : V, altJacobi br p q r = 0 := fun p hp q hq r ↦ by
    rw [J_cyc, J_cyc]
    exact hind (fun r' hr' ↦ by rw [← J_cyc, ← J_cyc]; exact hgen p hp q hq r' hr') r
  have h2' : ∀ p ∈ S, ∀ q r : V, altJacobi br p q r = 0 := fun p hp q r ↦ by
    rw [J_cyc]; exact hind (fun q' hq' ↦ by rw [← J_cyc]; exact h3' p hp q' hq' r) q
  intro p q r; exact hind (fun p' hp' ↦ h2' p' hp' q r) p

/-- Proposition `\ref{Jacobia3}` (`main.tex:1747-1762, 2805-2922`): an alternating bilinear bracket
`br` on `V = ιH(H) ⊕ span{e, f₀, eb}` extending the Lie bracket of a Euclidean metric Lie algebra
`(H, gH)` via `\eqref{b3abis}` with relations `\eqref{relations}` (`ρ ≠ 0`) satisfies the Jacobi
identity if and only if `IsA3JacobiSystem` (`\eqref{jacobi}`) holds. -/
theorem jacobi_a3_iff {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {gH : LinearMap.BilinForm ℝ H} (hgH : IsEuclideanBilin gH)
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (ιH : H →ₗ[ℝ] V)
    (hiso : ∀ u v : H, g (ιH u) (ιH v) = gH u v) {e f₀ eb : V}
    (htop : LinearMap.range ιH ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u : H, g (ιH u) e = 0 ∧ g (ιH u) f₀ = 0 ∧ g (ιH u) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1)
    (br : V →ₗ[ℝ] V →ₗ[ℝ] V) (hbr_self : ∀ p : V, br p p = 0)
    (hbr_H : ∀ u v : H, br (ιH u) (ιH v) = ιH ⁅u, v⁆)
    {ρ x z : ℝ} {X Y T U : H} {A B C : H →ₗ[ℝ] H}
    (hA : IsGSkewAdjoint gH A) (hB : IsGSkewAdjoint gH B) (hC : IsGSkewAdjoint gH C)
    (hρ : ρ ≠ 0) (hY : Y = (1 / ρ) • ((2 : ℝ) • U - (3 / ρ) • X)) (hT : T = (2 / ρ) • X - U)
    (hbr_eeb : br e eb = x • e) (hbr_ef : br e f₀ = 0)
    (hbr_ebf : br eb f₀ = z • e - (1 / 2 * x) • f₀)
    (hbr_eu : ∀ u : H, br e (ιH u) = gH X u • e + ιH (A u))
    (hbr_ebu : ∀ u : H, br eb (ιH u) =
      gH Y u • e - gH X u • eb + gH T u • f₀ + ιH (B u))
    (hbr_fu : ∀ u : H, br f₀ (ιH u) = gH U u • e + ιH (C u)) :
    (∀ p q r : V, br p (br q r) + br q (br r p) + br r (br p q) = 0) ↔
      IsA3JacobiSystem gH hgH.nondegenerate x z X Y T U A B C := by
  have hndH := hgH.nondegenerate
  have hsymmH := hgH.symm
  have hskew : ∀ p q : V, br q p = -br p q := fun p q ↦ by
    have h := hbr_self (p + q)
    simp only [map_add, LinearMap.add_apply, hbr_self, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have dec0 := fun {ce cf ceb : ℝ} {w : H} ↦ a3_decomp_eq_zero_iff hgH hg ιH hiso horth
    hee heb hef₀ hebf₀ heeb hf₀f₀ (ce := ce) (cf := cf) (ceb := ceb) (w := w)
  have hskA : ∀ u v : H, gH u (A v) = -gH (A u) v := fun u v ↦ by
    have h := (isGSkewAdjoint_iff gH A).mp hA u v; linarith
  have hskB : ∀ u v : H, gH u (B v) = -gH (B u) v := fun u v ↦ by
    have h := (isGSkewAdjoint_iff gH B).mp hB u v; linarith
  have hskC : ∀ u v : H, gH u (C v) = -gH (C u) v := fun u v ↦ by
    have h := (isGSkewAdjoint_iff gH C).mp hC u v; linarith
  have eqH : ∀ {p : H}, (∀ u : H, gH p u = 0) → p = 0 := fun h ↦ hndH.1 _ h
  change (∀ p q r : V, altJacobi br p q r = 0) ↔ _
  rw [alternating_jacobi_span_iff br hbr_self ιH htop, isA3JacobiSystem_iff]
  dsimp only [altJacobi]
  have jH : ∀ u v w : H,
      br (ιH u) (br (ιH v) (ιH w)) + br (ιH v) (br (ιH w) (ιH u)) +
        br (ιH w) (br (ιH u) (ιH v)) = 0 := fun u v w ↦ by
    simp only [hbr_H, ← map_add, lie_jacobi, map_zero]
  have jl : br e (br eb f₀) + br eb (br f₀ e) + br f₀ (br e eb) = 0 := by
    rw [hbr_ebf, hskew e f₀, hbr_ef, hbr_eeb, neg_zero, map_zero, add_zero, map_sub, map_smul,
      map_smul, map_smul, hbr_self, hbr_ef, hskew e f₀, hbr_ef]; simp
  have jeeb : ∀ u : H, br e (br eb (ιH u)) + br eb (br (ιH u) e) + br (ιH u) (br e eb) =
      (-gH (x • X + B X - A Y) u) • e + gH (A T) u • f₀ + (-gH (A X) u) • eb +
        ιH ((A.comp B - B.comp A - x • A) u) := fun u ↦ by
    rw [hbr_ebu u, hskew e (ιH u), hbr_eu u, hbr_eeb]
    simp only [map_add, map_sub, map_neg, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, hskew e (ιH u), hskew e eb,
      hbr_self, hbr_eeb, hbr_ef, hbr_eu, hbr_ebu, smul_add, smul_smul, smul_zero,
      neg_add_rev, neg_sub]
    rw [hskB X u, hskA Y u, hskA T u, hskA X u]
    module
  have jeef : ∀ u : H, br e (br f₀ (ιH u)) + br f₀ (br (ιH u) e) + br (ιH u) (br e f₀) =
      (-gH (C X - A U) u) • e + (0 : ℝ) • f₀ + (0 : ℝ) • eb +
        ιH ((A.comp C - C.comp A) u) := fun u ↦ by
    rw [hbr_fu u, hskew e (ιH u), hbr_eu u, hbr_ef]
    simp only [map_add, map_sub, map_neg, map_smul, map_zero, LinearMap.sub_apply,
      LinearMap.comp_apply, hbr_self, hbr_eu, hbr_fu, hskew e f₀, hbr_ef, neg_zero, smul_zero,
      add_zero, zero_smul]
    rw [hskC X u, hskA U u]
    module
  have jfeb : ∀ u : H, br f₀ (br eb (ιH u)) + br eb (br (ιH u) f₀) + br (ιH u) (br f₀ eb) =
      gH ((2 * z) • X + (1 / 2 * x) • U + C Y - B U) u • e +
        gH (C T - (1 / 2 * x) • X) u • f₀ + (-gH (C X) u) • eb +
        ιH (-(B.comp C - C.comp B - (z • A - (1 / 2 * x) • C)) u) := fun u ↦ by
    rw [hbr_ebu u, hskew f₀ (ιH u), hbr_fu u, hskew eb f₀, hbr_ebf]
    simp only [map_add, map_sub, map_neg, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, hskew e (ιH u), hskew e eb,
      hskew f₀ (ιH u), hbr_self, hbr_eeb, hbr_ef, hskew eb f₀, hbr_ebf, hskew e f₀,
      hbr_eu, hbr_ebu, hbr_fu, smul_sub, smul_smul, smul_zero, neg_zero, neg_sub]
    rw [hskC Y u, hskB U u, hskC T u, hskC X u]
    module
  have jeH : ∀ u v : H, br e (br (ιH u) (ιH v)) + br (ιH u) (br (ιH v) e) +
      br (ιH v) (br e (ιH u)) =
      gH (adJ gH hndH X u) v • e + (0 : ℝ) • f₀ + (0 : ℝ) • eb +
        ιH (A ⁅u, v⁆ - (⁅u, A v⁆ + ⁅A u, v⁆ - gH X v • A u + gH X u • A v)) := fun u v ↦ by
    rw [hbr_H u v, hbr_eu ⁅u, v⁆, hskew e (ιH v), hbr_eu v, hbr_eu u]
    simp only [map_add, map_sub, map_neg, map_smul, hskew e (ιH u), hskew e (ιH v),
      hbr_eu, hbr_H, apply_adJ, lie_comm_neg v (A u), zero_smul]
    module
  have jfH : ∀ u v : H, br f₀ (br (ιH u) (ιH v)) + br (ιH u) (br (ιH v) f₀) +
      br (ιH v) (br f₀ (ιH u)) =
      gH ((adJ gH hndH U - wedgeEnd gH U X) u) v • e + (0 : ℝ) • f₀ + (0 : ℝ) • eb +
        ιH (C ⁅u, v⁆ - (⁅u, C v⁆ + ⁅C u, v⁆ - gH U v • A u + gH U u • A v)) := fun u v ↦ by
    rw [hbr_H u v, hbr_fu ⁅u, v⁆, hskew f₀ (ιH v), hbr_fu v, hbr_fu u]
    simp only [map_add, map_sub, map_neg, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      hskew e (ιH u), hskew e (ιH v), hbr_eu, hbr_H, apply_adJ, wedgeEnd_apply,
      lie_comm_neg v (C u), zero_smul, hsymmH.eq X v, hsymmH.eq U v]
    module
  have jebH : ∀ u v : H, br eb (br (ιH u) (ιH v)) + br (ιH u) (br (ιH v) eb) +
      br (ιH v) (br eb (ιH u)) =
      (gH Y ⁅u, v⁆ - 2 * gH Y u * gH X v + 2 * gH X u * gH Y v -
        gH T u * gH U v + gH T v * gH U u) • e +
      (gH T ⁅u, v⁆ + gH X u * gH T v - gH X v * gH T u) • f₀ +
      (-gH X ⁅u, v⁆) • eb +
      ιH (B ⁅u, v⁆ - (⁅u, B v⁆ + ⁅B u, v⁆ - gH Y v • A u + gH X v • B u - gH T v • C u +
        gH Y u • A v - gH X u • B v + gH T u • C v)) := fun u v ↦ by
    rw [hbr_H u v, hbr_ebu ⁅u, v⁆, hskew eb (ιH v), hbr_ebu v, hbr_ebu u]
    simp only [map_add, map_sub, map_neg, map_smul, hskew e (ιH u), hskew e (ιH v),
      hskew eb (ιH u), hskew eb (ιH v), hskew f₀ (ιH u), hskew f₀ (ιH v), hbr_eu, hbr_ebu,
      hbr_fu, hbr_H, lie_comm_neg v (B u), smul_add, smul_sub, smul_smul, neg_add_rev, neg_sub]
    module
  constructor
  · rintro ⟨-, -, heeb0, heef0, hfeb0, heH0, hebH0, jfH0⟩
    have c_eeb := fun u ↦ dec0.mp (jeeb u ▸ heeb0 u)
    have c_eef := fun u ↦ dec0.mp (jeef u ▸ heef0 u)
    have c_feb := fun u ↦ dec0.mp (jfeb u ▸ hfeb0 u)
    have c_eH := fun u v ↦ dec0.mp (jeH u v ▸ heH0 u v)
    have c_ebH := fun u v ↦ dec0.mp (jebH u v ▸ hebH0 u v)
    have c_fH := fun u v ↦ dec0.mp (jfH u v ▸ jfH0 u v)
    have hCX : C X = 0 := eqH fun u ↦ by linarith [(c_feb u).2.2.1]
    have hCX_AU : C X - A U = 0 := eqH fun u ↦ by linarith [(c_eef u).1]
    have hAU : A U = 0 := (sub_eq_zero.mp hCX_AU).symm.trans hCX
    refine ⟨LinearMap.ext fun u ↦ sub_eq_zero.mp (c_eeb u).2.2.2,
      LinearMap.ext fun u ↦ (c_eef u).2.2.2,
      LinearMap.ext fun u ↦ sub_eq_zero.mp (neg_eq_zero.mp (c_feb u).2.2.2),
      LinearMap.ext fun u ↦ eqH fun v ↦ (c_eH u v).1,
      LinearMap.ext fun u ↦ sub_eq_zero.mp (eqH fun v ↦ (c_fH u v).1),
      eqH fun u ↦ by linarith [(c_eeb u).2.2.1], hCX,
      eqH fun u ↦ (c_eeb u).2.1, hAU, eqH fun u ↦ (c_feb u).1,
      eqH fun u ↦ by linarith [(c_eeb u).1],
      sub_eq_zero.mp (eqH fun u ↦ (c_feb u).2.1),
      fun u v ↦ sub_eq_zero.mp (c_eH u v).2.2.2,
      fun u v ↦ sub_eq_zero.mp (c_ebH u v).2.2.2,
      fun u v ↦ sub_eq_zero.mp (c_fH u v).2.2.2⟩
  · rintro ⟨hAB, hAC, hBC, hJX, hJU, hAX, hCX, hAT, hAU, hzU, hxX, hCT, hAder, hBder, hCder⟩
    have hX_lie : ∀ u v : H, gH X ⁅u, v⁆ = 0 := fun u v ↦ by
      have h := congrArg (fun f : H →ₗ[ℝ] H ↦ gH (f u) v) hJX
      simpa only [apply_adJ, LinearMap.zero_apply, map_zero] using h
    have hU_lie : ∀ u v : H, gH U ⁅u, v⁆ = gH U u * gH X v - gH X u * gH U v := fun u v ↦ by
      have h := congrArg (fun f : H →ₗ[ℝ] H ↦ gH (f u) v) hJU
      simpa only [apply_adJ, wedgeEnd_apply, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul] using h
    refine ⟨jH, jl, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
    · rw [jeeb u]; apply dec0.mpr
      exact ⟨by rw [hxX, map_zero, LinearMap.zero_apply, neg_zero], by simp [hAT], by simp [hAX],
        by rw [LinearMap.sub_apply, hAB]; exact sub_self _⟩
    · rw [jeef u]; apply dec0.mpr
      exact ⟨by simp [hCX, hAU], rfl, rfl, by rw [hAC]; rfl⟩
    · rw [jfeb u]; apply dec0.mpr
      exact ⟨by rw [hzU, map_zero, LinearMap.zero_apply], by simp [hCT], by simp [hCX],
        by rw [LinearMap.sub_apply, hBC, sub_self, neg_zero]⟩
    · rw [jeH u v]; apply dec0.mpr
      exact ⟨by simp [hJX], rfl, rfl, sub_eq_zero.mpr (hAder u v)⟩
    · rw [jebH u v]; apply dec0.mpr
      refine ⟨?_, ?_, by simp [hX_lie u v], sub_eq_zero.mpr (hBder u v)⟩
      · rw [hY, hT]
        simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
          hX_lie u v, hU_lie u v, hsymmH.eq U v, hsymmH.eq U u, hsymmH.eq X v, hsymmH.eq X u]
        field_simp; ring
      · rw [hT]
        simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
          hX_lie u v, hU_lie u v]
        ring
    · rw [jfH u v]; apply dec0.mpr
      exact ⟨by simp [hJU], rfl, rfl, sub_eq_zero.mpr (hCder u v)⟩

private theorem comm_skewPart_eq_of_comm_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ H] {gH : LinearMap.BilinForm ℝ H} (hgH : IsEuclideanBilin gH)
    {P M R : H →ₗ[ℝ] H} (hP : IsGSkewAdjoint gH P) (hR : IsGSkewAdjoint gH R)
    (hPM : P.comp M - M.comp P = R) :
    let K := (1 / 2 : ℝ) • (M - gAdjoint gH hgH.nondegenerate M)
    P.comp K - K.comp P = R := by
  intro K
  have hnd := hgH.nondegenerate
  let S : H →ₗ[ℝ] H := (1 / 2 : ℝ) • (M + gAdjoint gH hnd M)
  have hK : IsGSkewAdjoint gH K := (isGSkewAdjoint_iff gH K).mpr fun u v ↦ by
    simp only [K, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, smul_eq_mul,
      apply_gAdjoint, apply_apply_gAdjoint hgH.symm hnd]
    ring
  have hPS_sa : IsGSelfAdjoint gH (P.comp S - S.comp P) :=
    (isGSelfAdjoint_iff gH _).mpr fun u v ↦ by
      have hPu := (isGSkewAdjoint_iff gH P).mp hP
      have hSu : ∀ a b : H, gH (S a) b = gH a (S b) := fun a b ↦ by
        simp only [S, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, smul_eq_mul,
          apply_gAdjoint, apply_apply_gAdjoint hgH.symm hnd]
        ring
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      rw [hPu (S u) v, hSu u (P v), hSu (P u) v, hPu u (S v)]
      ring
  have hKS : K + S = M := by
    ext u; simp only [K, S, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
    module
  have hsplit : (P.comp K - K.comp P) + (P.comp S - S.comp P) = R := by
    rw [← hPM, ← hKS]
    ext u; simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add]
    abel
  have hPS_sk : IsGSkewAdjoint gH (P.comp S - S.comp P) := by
    rw [eq_sub_of_add_eq' hsplit]; exact hR.sub (hP.comm hK)
  have hPS0 : P.comp S - S.comp P = 0 := LinearMap.ext fun u ↦
    sub_eq_zero.mp (hnd.1 _ fun v ↦ by
      rw [LinearMap.zero_apply, sub_zero]
      have h1 := (isGSelfAdjoint_iff gH _).mp hPS_sa u v
      have h2 := (isGSkewAdjoint_iff gH _).mp hPS_sk u v
      linarith)
  simpa [hPS0] using hsplit

/-- Repaired reduction of `\eqref{jacobi}` (`main.tex:1767-1805`): on a Euclidean metric Lie
algebra `(H, gH)` with `X ≠ 0`, `Y = (1 / ρ) • (2 • U - (3 / ρ) • X)`, and
`T = (2 / ρ) • X - U`, `IsA3JacobiSystem` holds if and only if `x = z = 0`, `A = 0`,
`B = (gH T X / gH X X) • C`, `C X = C U = 0`, `C` is a derivation of `H`,
`C = 0 ∨ ∃ c : ℝ, U = c • X`, `X ∈ [H, H]^⊥`, `gH U ⁅U, X⁆ = gH U U * gH X X - gH X U ^ 2`,
and `gH U ⁅u, p⁆ = 0` for all `u` and all `p ⊥ span{X, U}`. -/
theorem jacobi_a3_system_iff {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {gH : LinearMap.BilinForm ℝ H} (hgH : IsEuclideanBilin gH)
    {ρ x z : ℝ} {X Y T U : H} {A B C : H →ₗ[ℝ] H}
    (hA : IsGSkewAdjoint gH A) (hB : IsGSkewAdjoint gH B) (hC : IsGSkewAdjoint gH C)
    (hY : Y = (1 / ρ) • ((2 : ℝ) • U - (3 / ρ) • X)) (hT : T = (2 / ρ) • X - U)
    (hX : X ≠ 0) :
    IsA3JacobiSystem gH hgH.nondegenerate x z X Y T U A B C ↔
      x = 0 ∧ z = 0 ∧ A = 0 ∧ B = (gH T X / gH X X) • C ∧ C X = 0 ∧ C U = 0 ∧
      (C = 0 ∨ ∃ c : ℝ, U = c • X) ∧
      (∀ u v : H, C ⁅u, v⁆ = ⁅u, C v⁆ + ⁅C u, v⁆) ∧
      (∀ u v : H, gH X ⁅u, v⁆ = 0) ∧
      gH U ⁅U, X⁆ = gH U U * gH X X - gH X U ^ 2 ∧
      (∀ u p : H, gH p X = 0 → gH p U = 0 → gH U ⁅u, p⁆ = 0) := by
  have hndH := hgH.nondegenerate
  have hsymm := hgH.symm
  have hgXX : gH X X ≠ 0 := (hgH.pos hX).ne'
  constructor
  · rintro ⟨-, -, -, hJX, hJU, hAX, hCX, -, hAU, hzU, hxX, hCT, hAder, hBder, hCder⟩
    have hAY : A Y = 0 := by rw [hY, map_smul, map_sub, map_smul, map_smul, hAU, hAX]; simp
    have hBX_eq : B X = -(x • X) := by
      calc B X = (x • X + B X - A Y) - x • X + A Y := by abel
        _ = -(x • X) := by rw [hxX, hAY]; simp
    have hBXX : gH (B X) X = 0 := by
      have h := (isGSkewAdjoint_iff gH B).mp hB X X
      rw [hsymm.eq X (B X)] at h; linarith
    have hx : x = 0 := by
      rw [hBX_eq, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at hBXX
      exact (mul_eq_zero.mp (neg_eq_zero.mp hBXX)).resolve_right hgXX
    have hBX : B X = 0 := by simp [hBX_eq, hx]
    have hCT0 : C T = 0 := by simpa [hx] using hCT
    have hU_eq : U = (2 / ρ) • X - T := by rw [hT]; abel
    have hCU : C U = 0 := by rw [hU_eq, map_sub, map_smul, hCX, hCT0]; simp
    have hCY : C Y = 0 := by rw [hY, map_smul, map_sub, map_smul, map_smul, hCU, hCX]; simp
    let M : H →ₗ[ℝ] H := (LieAlgebra.ad ℝ H X : H →ₗ[ℝ] H)
    let K : H →ₗ[ℝ] H := (1 / 2 : ℝ) • (M - gAdjoint gH hndH M)
    have hAM : A.comp M - M.comp A = gH X X • A := LinearMap.ext fun u ↦ by
      have h := hAder u X
      rw [hAX, lie_zero, zero_add, smul_zero, add_zero, lie_comm_neg u X, lie_comm_neg (A u) X,
        map_neg] at h
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, M,
        LieAlgebra.ad_apply]
      calc A ⁅X, u⁆ - ⁅X, A u⁆ =
          -(-A ⁅X, u⁆ - (-⁅X, A u⁆ - gH X X • A u)) + gH X X • A u := by abel
        _ = gH X X • A u := by rw [sub_eq_zero.mpr h, neg_zero, zero_add]
    have hAK : A.comp K - K.comp A = gH X X • A :=
      comm_skewPart_eq_of_comm_eq hgH hA (hA.smul (gH X X)) hAM
    have hA0 : A = 0 := eq_zero_of_isGSkewAdjoint_comm_eq_smul hgH A K hA hgXX hAK
    have hC_der : ∀ u v : H, C ⁅u, v⁆ = ⁅u, C v⁆ + ⁅C u, v⁆ := fun u v ↦ by
      simpa [hA0] using hCder u v
    have hCM : C.comp M - M.comp C = 0 := LinearMap.ext fun u ↦ by
      have h := hC_der u X
      rw [hCX, lie_zero, zero_add, lie_comm_neg u X, lie_comm_neg (C u) X, map_neg] at h
      exact sub_eq_zero.mpr (neg_inj.mp h)
    have hCK : C.comp K - K.comp C = 0 :=
      comm_skewPart_eq_of_comm_eq hgH hC (isGSkewAdjoint_zero gH) hCM
    have hBM : B.comp M - M.comp B = (-gH X X) • B + gH T X • C := LinearMap.ext fun u ↦ by
      have h := hBder u X
      simp only [hA0, hBX, hCX, lie_zero, zero_add, LinearMap.zero_apply, smul_zero, sub_zero,
        add_zero, lie_comm_neg u X, lie_comm_neg (B u) X, map_neg] at h
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, neg_smul, M, LieAlgebra.ad_apply]
      calc B ⁅X, u⁆ - ⁅X, B u⁆ =
          -(-B ⁅X, u⁆ - (-⁅X, B u⁆ + gH X X • B u - gH T X • C u)) +
            (-(gH X X • B u) + gH T X • C u) := by abel
        _ = -(gH X X • B u) + gH T X • C u := by rw [sub_eq_zero.mpr h, neg_zero, zero_add]
    have hBK : B.comp K - K.comp B = (-gH X X) • B + gH T X • C :=
      comm_skewPart_eq_of_comm_eq hgH hB ((hB.smul (-gH X X)).add (hC.smul (gH T X))) hBM
    let μ : ℝ := gH T X / gH X X
    let D : H →ₗ[ℝ] H := B - μ • C
    have hDK : D.comp K - K.comp D = (-gH X X) • D := by
      have hμ : gH T X = gH X X * μ := by dsimp only [μ]; field_simp
      have hsub : D.comp K - K.comp D = (B.comp K - K.comp B) - μ • (C.comp K - K.comp C) := by
        ext u; simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          map_sub, map_smul]; module
      rw [hsub, hBK, hCK, smul_zero, sub_zero]
      ext u; simp only [D, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        neg_smul, smul_sub, smul_smul, hμ]; module
    have hD0 : D = 0 := eq_zero_of_isGSkewAdjoint_comm_eq_smul hgH D K
      (hB.sub (hC.smul μ)) (neg_ne_zero.mpr hgXX) hDK
    have hB_eq : B = μ • C := sub_eq_zero.mp hD0
    have hBU : B U = 0 := by rw [hB_eq, LinearMap.smul_apply, hCU, smul_zero]
    have hz : z = 0 := by
      have hz0 : (2 * z) • X = 0 := by simpa [hx, hCY, hBU] using hzU
      linarith [(smul_eq_zero.mp hz0).resolve_right hX]
    have hCU_or : C = 0 ∨ ∃ c : ℝ, U = c • X := by
      let W : H := μ • X - T
      have hCW : C W = 0 := by simp [W, map_sub, map_smul, hCX, hCT0]
      have hXW : gH X W = 0 := (hsymm.eq X W).trans (by
        simp only [W, μ, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul]
        field_simp; ring)
      have hWW_eq : gH X W * μ - gH T W = gH W W := by
        have hWT : gH W W = -gH T W := by
          calc gH W W = gH (μ • X - T) W := rfl
            _ = μ * gH X W - gH T W := by
              simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
            _ = -gH T W := by rw [hXW, mul_zero, zero_sub]
        rw [hXW, zero_mul, zero_sub, ← hWT]
      have hWW : ∀ u : H, gH W W • C u = 0 := fun u ↦ by
        have h := hBder u W
        rw [hA0, hB_eq] at h
        simp only [LinearMap.smul_apply, LinearMap.zero_apply, hC_der u W, hCW, lie_zero, zero_add,
          smul_lie, smul_zero, sub_zero, add_zero, smul_smul] at h
        have h0 : (gH X W * μ - gH T W) • C u = 0 := by
          calc (gH X W * μ - gH T W) • C u =
              (μ • ⁅C u, W⁆ + (gH X W * μ) • C u - gH T W • C u) - μ • ⁅C u, W⁆ := by module
            _ = 0 := by rw [← h, sub_self]
        rwa [hWW_eq] at h0
      by_cases hW : W = 0
      · right; refine ⟨2 / ρ - μ, ?_⟩
        rw [sub_smul, ← (sub_eq_zero.mp hW).symm, hU_eq]
      · left; ext u; exact (smul_eq_zero.mp (hWW u)).resolve_left (hgH.pos hW).ne'
    have hX_lie : ∀ u v : H, gH X ⁅u, v⁆ = 0 := fun u v ↦ by
      simpa [apply_adJ] using congrArg (fun f : H →ₗ[ℝ] H ↦ gH (f u) v) hJX
    have hUUX : gH U ⁅U, X⁆ = gH U U * gH X X - gH X U ^ 2 := by
      have h := congrArg (fun f : H →ₗ[ℝ] H ↦ gH (f U) X) hJU
      simp only [apply_adJ, wedgeEnd_apply, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hsymm.eq U X] at h
      linarith
    have hUp : ∀ u p : H, gH p X = 0 → gH p U = 0 → gH U ⁅u, p⁆ = 0 := fun u p hpX hpU ↦ by
      have h := congrArg (fun f : H →ₗ[ℝ] H ↦ gH (f p) u) hJU
      simp only [apply_adJ, wedgeEnd_apply, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hsymm.eq U p, hsymm.eq X p, hpU, hpX, zero_mul,
        sub_zero, lie_comm_neg p u, map_neg] at h
      linarith
    exact ⟨hx, hz, hA0, hB_eq, hCX, hCU, hCU_or, hC_der, hX_lie, hUUX, hUp⟩
  · rintro ⟨rfl, rfl, rfl, rfl, hCX, hCU, hCU_or, hCder, hX_lie, hUUX, hUp⟩
    let μ : ℝ := gH T X / gH X X
    have hCT : C T = 0 := by rw [hT, map_sub, map_smul, hCX, hCU]; simp
    have hCY : C Y = 0 := by rw [hY, map_smul, map_sub, map_smul, map_smul, hCU, hCX]; simp
    have hJX : adJ gH hndH X = 0 := LinearMap.ext fun u ↦
      sub_eq_zero.mp (hndH.1 _ fun v ↦ by simp [apply_adJ, hX_lie u v])
    have hJU : adJ gH hndH U = wedgeEnd gH U X := by
      let F (u v : H) : ℝ := gH U ⁅u, v⁆ - (gH U u * gH X v - gH X u * gH U v)
      have F_add_l : ∀ u₁ u₂ v : H, F (u₁ + u₂) v = F u₁ v + F u₂ v := fun u₁ u₂ v ↦ by
        simp only [F, add_lie, map_add]; ring
      have F_add_r : ∀ u v₁ v₂ : H, F u (v₁ + v₂) = F u v₁ + F u v₂ := fun u v₁ v₂ ↦ by
        simp only [F, lie_add, map_add]; ring
      have F_smul_l : ∀ (c : ℝ) (u v : H), F (c • u) v = c * F u v := fun c u v ↦ by
        simp only [F, smul_lie, map_smul, smul_eq_mul]; ring
      have F_smul_r : ∀ (c : ℝ) (u v : H), F u (c • v) = c * F u v := fun c u v ↦ by
        simp only [F, lie_smul, map_smul, smul_eq_mul]; ring
      have F_skew : ∀ u v : H, F v u = -F u v := fun u v ↦ by
        dsimp only [F]; rw [lie_comm_neg v u, map_neg]; ring
      have F_self : ∀ u : H, F u u = 0 := fun u ↦ by
        dsimp only [F]; rw [lie_self, map_zero]; ring
      have F_UX : F U X = 0 := by dsimp only [F]; rw [hUUX, hsymm.eq U X]; ring
      have F_perp_r : ∀ u p : H, gH p X = 0 → gH p U = 0 → F u p = 0 := fun u p hpX hpU ↦ by
        dsimp only [F]; rw [hUp u p hpX hpU, hsymm.eq U p, hsymm.eq X p, hpU, hpX]; ring
      have F_perp_l : ∀ p v : H, gH p X = 0 → gH p U = 0 → F p v = 0 := fun p v hpX hpU ↦ by
        rw [F_skew, F_perp_r v p hpX hpU, neg_zero]
      have hdecomp : ∀ u : H, ∃ (cx cu : ℝ) (p : H),
          u = cx • X + cu • U + p ∧ gH p X = 0 ∧ gH p U = 0 := fun u ↦ by
        let α₀ := gH U X / gH X X
        let U' := U - α₀ • X
        have hU'X : gH U' X = 0 := by
          dsimp only [U', α₀]
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          field_simp; ring
        by_cases hU'0 : U' = 0
        · have hU_col : U = α₀ • X := sub_eq_zero.mp hU'0
          have hpX : gH (u - (gH u X / gH X X) • X) X = 0 := by
            simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
            field_simp; ring
          refine ⟨gH u X / gH X X, 0, u - (gH u X / gH X X) • X, by module, hpX, ?_⟩
          rw [hU_col, map_smul, smul_eq_mul, hpX, mul_zero]
        · have hgU' : gH U' U' ≠ 0 := (hgH.pos hU'0).ne'
          let c₁ := gH u X / gH X X
          let c₂ := gH u U' / gH U' U'
          let p := u - c₁ • X - c₂ • U'
          have hpX : gH p X = 0 := by
            simp only [p, c₁, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
              smul_eq_mul, hU'X]
            field_simp; ring
          have hpU' : gH p U' = 0 := by
            have hXU' : gH X U' = 0 := (hsymm.eq X U').trans hU'X
            simp only [p, c₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
              smul_eq_mul, hXU']
            field_simp; ring
          have hpU : gH p U = 0 := by
            rw [show U = U' + α₀ • X by dsimp [U']; abel, map_add, map_smul, smul_eq_mul,
              hpU', hpX]
            ring
          exact ⟨c₁ - c₂ * α₀, c₂, p, by dsimp [p, U']; module, hpX, hpU⟩
      refine LinearMap.ext fun u ↦ sub_eq_zero.mp (hndH.1 _ fun v ↦ ?_)
      obtain ⟨cx₁, cu₁, p₁, h₁, hp₁X, hp₁U⟩ := hdecomp u
      obtain ⟨cx₂, cu₂, p₂, h₂, hp₂X, hp₂U⟩ := hdecomp v
      have hF0 : F u v = 0 := by
        simp only [h₁, h₂, F_add_l, F_add_r, F_perp_l _ _ hp₁X hp₁U, F_perp_r _ _ hp₂X hp₂U,
          F_smul_l, F_smul_r, F_self, F_UX, F_skew U X]
        ring
      simp only [map_sub, LinearMap.sub_apply, apply_adJ, wedgeEnd_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      linarith
    rw [isA3JacobiSystem_iff]
    refine ⟨by simp, by simp, ?_, hJX, hJU, rfl, hCX, rfl, rfl,
      by simp [hCY, hCU], by simp [hCX], by simp [hCT], fun _ _ ↦ by simp, ?_,
      fun u v ↦ by simp [hCder u v]⟩
    · ext u; simp [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
    · intro u v
      rcases hCU_or with rfl | ⟨c, rfl⟩
      · simp
      · have hT_eq : T = (2 / ρ - c) • X := by rw [hT, sub_smul]
        have hμ_eq : gH T X / gH X X = 2 / ρ - c := by
          rw [hT_eq, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hgXX]
        rw [hμ_eq, hT_eq]
        simp only [LinearMap.smul_apply, LinearMap.zero_apply, hCder u v, lie_smul, smul_lie,
          map_smul, smul_eq_mul, smul_zero, sub_zero, add_zero, smul_add, smul_smul]
        module

/-- Variant of `jacobi_a3_system_iff` stated directly under the forward Codazzi relations
`X = ρ • (ρ • Y + 2 • T)` and `U = (2 * ρ) • Y + 3 • T` (`ρ ≠ 0`). -/
theorem jacobi_a3_system_of_relations_iff {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    [FiniteDimensional ℝ H] {gH : LinearMap.BilinForm ℝ H} (hgH : IsEuclideanBilin gH)
    {ρ x z : ℝ} {X Y T U : H} {A B C : H →ₗ[ℝ] H}
    (hA : IsGSkewAdjoint gH A) (hB : IsGSkewAdjoint gH B) (hC : IsGSkewAdjoint gH C)
    (hρ : ρ ≠ 0) (hX_rel : X = ρ • (ρ • Y + (2 : ℝ) • T))
    (hU_rel : U = (2 * ρ) • Y + (3 : ℝ) • T) (hX : X ≠ 0) :
    IsA3JacobiSystem gH hgH.nondegenerate x z X Y T U A B C ↔
      x = 0 ∧ z = 0 ∧ A = 0 ∧ B = (gH T X / gH X X) • C ∧ C X = 0 ∧ C U = 0 ∧
      (C = 0 ∨ ∃ c : ℝ, U = c • X) ∧
      (∀ u v : H, C ⁅u, v⁆ = ⁅u, C v⁆ + ⁅C u, v⁆) ∧
      (∀ u v : H, gH X ⁅u, v⁆ = 0) ∧
      gH U ⁅U, X⁆ = gH U U * gH X X - gH X U ^ 2 ∧
      (∀ u p : H, gH p X = 0 → gH p U = 0 → gH U ⁅u, p⁆ = 0) := by
  obtain ⟨hY, hT⟩ := (a3_relations_iff hρ X Y T U).mp ⟨hX_rel, hU_rel⟩
  exact jacobi_a3_system_iff hgH hA hB hC hY hT hX

/-- 4D counterexample (`aff(1) × ℝ²` on `Fin 4 → ℝ` with `ρ = 1`) showing that in the converse of
`main.tex:1767-1772`, omitting `C = 0 ∨ ∃ c : ℝ, U = c • X` allows all 10 literal conditions to
hold while `IsA3JacobiSystem` fails. -/
theorem counterexample_jacobi_a3_system_literal :
    ∃ (H : Type) (_ : LieRing H) (_ : LieAlgebra ℝ H)
      (_ : FiniteDimensional ℝ H) (gH : LinearMap.BilinForm ℝ H)
      (hgH : IsEuclideanBilin gH) (X Y T U : H) (B C : H →ₗ[ℝ] H),
      IsGSkewAdjoint gH B ∧ IsGSkewAdjoint gH C ∧
      Y = (2 : ℝ) • U - (3 : ℝ) • X ∧ T = (2 : ℝ) • X - U ∧ X ≠ 0 ∧
      B = (gH T X / gH X X) • C ∧ C X = 0 ∧ C U = 0 ∧
      (∀ u v : H, C ⁅u, v⁆ = ⁅u, C v⁆ + ⁅C u, v⁆) ∧
      (∀ u v : H, gH X ⁅u, v⁆ = 0) ∧
      gH U ⁅U, X⁆ = gH U U * gH X X - gH X U ^ 2 ∧
      (∀ u p : H, gH p X = 0 → gH p U = 0 → gH U ⁅u, p⁆ = 0) ∧
      ¬ IsA3JacobiSystem gH hgH.nondegenerate 0 0 X Y T U 0 B C := by
  let br4 (u v : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, u 1 * v 0 - u 0 * v 1, 0, 0]
  let instLR : LieRing (Fin 4 → ℝ) :=
    { (inferInstance : AddCommGroup (Fin 4 → ℝ)) with
      bracket := br4
      add_lie := fun u v w ↦ by ext i; fin_cases i <;> simp [br4]; ring
      lie_add := fun u v w ↦ by ext i; fin_cases i <;> simp [br4]; ring
      lie_self := fun u ↦ by ext i; fin_cases i <;> simp [br4]; ring
      leibniz_lie := fun u v w ↦ by ext i; fin_cases i <;> simp [br4]; ring }
  have hbr : ∀ u v : Fin 4 → ℝ, @Bracket.bracket _ _ instLR.toBracket u v = br4 u v :=
    fun _ _ ↦ rfl
  let instLA : @LieAlgebra ℝ (Fin 4 → ℝ) _ instLR :=
    @LieAlgebra.mk ℝ (Fin 4 → ℝ) _ instLR inferInstance fun c u v ↦ by
      rw [hbr, hbr]; ext i; fin_cases i <;> simp [br4]; ring
  let gH : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
    LinearMap.mk₂ ℝ (fun u v ↦ ∑ i : Fin 4, u i * v i)
      (fun u₁ u₂ v ↦ by simp [Finset.sum_add_distrib, add_mul])
      (fun c u v ↦ by simp [Finset.mul_sum, mul_assoc])
      (fun u v₁ v₂ ↦ by simp [Finset.sum_add_distrib, mul_add])
      (fun c u v ↦ by simp [Finset.mul_sum, mul_left_comm])
  have hgH : IsEuclideanBilin gH := (isEuclideanBilin_iff gH).mpr
    ⟨⟨fun u v ↦ by simp [gH, mul_comm]⟩, fun u hu ↦ by
      have hex : ∃ i : Fin 4, u i ≠ 0 := by_contra fun h ↦ hu (by
        ext i; exact not_ne_iff.mp (forall_not_of_not_exists h i))
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (u i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩⟩
  let X : Fin 4 → ℝ := ![1, 0, 0, 0]
  let U : Fin 4 → ℝ := ![0, 1, 0, 0]
  let Y : Fin 4 → ℝ := (2 : ℝ) • U - (3 : ℝ) • X
  let T : Fin 4 → ℝ := (2 : ℝ) • X - U
  let C : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun u ↦ ![0, 0, -u 3, u 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
  let B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := (gH T X / gH X X) • C
  have hC : IsGSkewAdjoint gH C := (isGSkewAdjoint_iff gH C).mpr fun u v ↦ by
    simp [gH, C, Fin.sum_univ_four]
  refine ⟨Fin 4 → ℝ, instLR, instLA, inferInstance,
    gH, hgH, X, Y, T, U, B, C, hC.smul _, hC, rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have := congrFun h0 0; norm_num [X] at this
  · ext i; fin_cases i <;> simp [C, X]
  · ext i; fin_cases i <;> simp [C, U]
  · intro u v; rw [hbr, hbr, hbr]; ext i; fin_cases i <;> simp [C, br4]
  · intro u v; rw [hbr]; simp [gH, X, br4, Fin.sum_univ_four]
  · rw [hbr]; simp [gH, X, U, br4, Fin.sum_univ_four]
  · intro u p hpX hpU
    have hp0 : p 0 = 0 := by simpa [gH, X, Fin.sum_univ_four] using hpX
    have hp1 : p 1 = 0 := by simpa [gH, U, Fin.sum_univ_four] using hpU
    rw [hbr]; simp [gH, U, br4, Fin.sum_univ_four, hp0, hp1]
  · intro hsys
    have hBder := ((@isA3JacobiSystem_iff (Fin 4 → ℝ) instLR instLA inferInstance
      gH hgH.nondegenerate 0 0 X Y T U 0 B C).mp hsys).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hspec := hBder U ![0, 0, 1, 0]
    rw [hbr, hbr, hbr] at hspec
    have hval := congrFun hspec 3
    simp [B, C, gH, X, U, T, br4, Fin.sum_univ_four] at hval

end JacobiA3

end Papers.arxiv_2402_16381
