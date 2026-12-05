module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaesun Shin, Eunjoo Jeon, Taewon Cho,
   Namkyeong Cho, Youngjune Gwon, "Line Graph Vietoris-Rips Persistence Diagram for Topological
   Graph Representation Learning", arXiv:2412.17468 (v1), https://arxiv.org/abs/2412.17468v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17468.WLAndGNN

import Papers.arxiv_2412_17468.MultisetIntegration
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Encodable.Basic

/-!
# Unbounded-Order WL Simulation by GIN and PPGN

This module proves unbounded-graph-order Weisfeiler-Lehman simulation theorems for Graph
Isomorphism Networks (`GINNet`) and Provably Powerful Graph Networks (`PPGNNet`) for Shin, Jeon,
Cho, Cho, and Gwon (*Line Graph Vietoris-Rips Persistence Diagram for Topological Graph
Representation Learning*, `arXiv:2412.17468v1`), under standard Lean axioms.

Using the `ℤ[√2]`-linearly and even-odd `ℤ`-bilinearly independent sequence from
`Papers.arxiv_2412_17468.MultisetIntegration`, a single network simulates `T` rounds of `1-WL`
(for `GINNet`) or `2-FWL` / `3-WL` (for `PPGNNet`) uniformly across finite simple graphs of all
orders without any vertex-count cap.

## Main declarations

- `exists_ginNet_simulates_oneWL_unbounded`: uniform `GINNet` simulation of `T`-round `1-WL` across
  all finite simple graphs over a countable node-feature universe `χ`.
- `exists_ppgnNet_simulates_twoFWL_unbounded`: uniform `PPGNNet` simulation of `T`-round `2-FWL`
  (and `(T - 1)`-round `3-WL`) across all finite simple graphs over a countable node-feature
  universe `χ`.

## Source correspondence

From `main.tex` (`arXiv:2412.17468v1`):

- Section 2.2 (`Graph Neural Network`) and `\label{subsection:higher}`:
  `exists_ginNet_simulates_oneWL_unbounded`.
- Section 6.2–6.3:
  `exists_ppgnNet_simulates_twoFWL_unbounded`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2412_17468

private lemma fun_dim_one_eq_iff {d : ℕ} (hd : d = 1) {α : Type*} {f₁ f₂ : Fin d → α} :
    f₁ = f₂ ↔ f₁ ⟨0, by omega⟩ = f₂ ⟨0, by omega⟩ := by
  subst hd
  exact ⟨fun h ↦ congrFun h ⟨0, Nat.zero_lt_one⟩,
    fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩

/-! ### Section 1: Unbounded-Order `1-WL` Simulation by `GINNet` -/

private def embOneWLUnb {α : Type*} (S : Set α) :
    (t : ℕ) → OneWLColorType S t → OneWLColorType α t
  | 0, x => x.1
  | t + 1, p => (embOneWLUnb S t p.1, p.2.map (embOneWLUnb S t))

private lemma embOneWLUnb_injective {α : Type*} (S : Set α) (t : ℕ) :
    Function.Injective (embOneWLUnb S t) := by
  induction t with
  | zero => exact Subtype.val_injective
  | succ t ih =>
    exact fun p q hpq ↦ Prod.ext (ih (congrArg Prod.fst hpq))
      (Multiset.map_injective ih (congrArg Prod.snd hpq))

private lemma embOneWLUnb_oneWLColor {V α : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set α) (x₀ : V → α) (hx₀ : ∀ v, x₀ v ∈ S) (t : ℕ) (v : V) :
    embOneWLUnb S t (oneWLColor G (fun w ↦ (⟨x₀ w, hx₀ w⟩ : S)) t v) = oneWLColor G x₀ t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    simp only [oneWLColor_succ, embOneWLUnb, ih, Multiset.map_map, Function.comp_apply]; rfl

private lemma oneWLHist_embUnb {N : ℕ} {χ : Set (Fin N → ℝ)} {U : Type*} [Fintype U]
    (K : SimpleGraph U) [DecidableRel K.Adj] (z₀ : U → Fin N → ℝ) (hz₀ : ∀ u, z₀ u ∈ χ)
    (T : ℕ) :
    oneWLHist K z₀ T = (oneWLHist K (fun u ↦ (⟨z₀ u, hz₀ u⟩ : χ)) T).map (embOneWLUnb χ T) := by
  simp only [oneWLHist_def, Multiset.map_map, Function.comp_apply]
  exact Multiset.map_congr rfl fun u _ ↦ (embOneWLUnb_oneWLColor K χ z₀ hz₀ T u).symm

private noncomputable def unboundedGINNet {N : ℕ} (χ : Set (Fin N → ℝ)) (T : ℕ) (g : ℕ → ℝ)
    (code : ∀ k : ℕ, OneWLColorType χ k → ℕ)
    (stepVal : ∀ k : ℕ, OneWLColorType χ (k + 1) → ℝ) : GINNet N := by
  classical
  exact GINNet.mk T (fun _ ↦ 1)
    (fun x _ ↦ if hx : x ∈ χ then g (code 0 ⟨x, hx⟩) else 0)
    (fun _ ↦ Real.sqrt 2)
    (fun k y _ ↦
      if h : ∃ p : OneWLColorType χ (k.1 + 1), stepVal k.1 p = y 0 then
        g (code (k.1 + 1) h.choose)
      else 0)

private lemma unboundedGINNet_evalAt {N : ℕ} (χ : Set (Fin N → ℝ)) (T : ℕ) (g : ℕ → ℝ)
    (hg_step : ∀ (a₁ a₂ : ℕ) (M₁ M₂ : Multiset ℕ),
      (1 + Real.sqrt 2) * g a₁ + (M₁.map g).sum =
        (1 + Real.sqrt 2) * g a₂ + (M₂.map g).sum →
      a₁ = a₂ ∧ M₁ = M₂)
    (code : ∀ k : ℕ, OneWLColorType χ k → ℕ) (hcode : ∀ k, Function.Injective (code k))
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ) (k : ℕ) (hk : k ≤ T) (w : V) :
    let stepVal := fun m (p : OneWLColorType χ (m + 1)) ↦
      (1 + Real.sqrt 2) * g (code m p.1) + (p.2.map (fun c ↦ g (code m c))).sum
    (unboundedGINNet χ T g code stepVal).evalAt G x₀ k hk w =
      fun _ ↦ g (code k (oneWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) k w)) := by
  classical
  intro stepVal
  have hstep_inj : ∀ m : ℕ, Function.Injective (stepVal m) := by
    intro m p q hpq
    dsimp only [stepVal] at hpq
    have hmap_rew : ∀ M : Multiset (OneWLColorType χ m),
        (M.map (fun c ↦ g (code m c))).sum = ((M.map (code m)).map g).sum :=
      fun M ↦ by simp only [Multiset.map_map, Function.comp_apply]
    rw [hmap_rew p.2, hmap_rew q.2] at hpq
    obtain ⟨h1, h2⟩ := hg_step _ _ _ _ hpq
    exact Prod.ext (hcode m h1) (Multiset.map_injective (hcode m) h2)
  induction k generalizing w with
  | zero =>
    ext i
    simp only [GINNet.evalAt_zero, unboundedGINNet, oneWLColor_zero]
    split_ifs with hx
    · rfl
    · exact False.elim (hx (hx₀ w))
  | succ k ih =>
    let p : OneWLColorType χ (k + 1) := oneWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) (k + 1) w
    have harg : ((1 + (unboundedGINNet χ T g code stepVal).eps ⟨k, hk⟩) •
        (unboundedGINNet χ T g code stepVal).evalAt G x₀ k (Nat.le_of_lt hk) w +
        ∑ u ∈ G.neighborFinset w,
          (unboundedGINNet χ T g code stepVal).evalAt G x₀ k (Nat.le_of_lt hk) u)
        ⟨0, Nat.zero_lt_one⟩ = stepVal k p := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        ih (Nat.le_of_lt hk)]
      simp only [unboundedGINNet, stepVal, p, oneWLColor_succ, Multiset.map_map,
        Function.comp_apply]
      rfl
    ext i; fin_cases i
    dsimp only [GINNet.evalAt_succ, unboundedGINNet]
    split_ifs with h
    · exact congrArg (fun q ↦ g (code (k + 1) q)) (hstep_inj k (h.choose_spec.trans harg))
    · exact False.elim (h ⟨p, harg.symm⟩)

/-- **Unbounded-Order GIN Simulates 1-WL**: for any countable node-feature universe
`χ : Set (Fin N → ℝ)` and round count `T : ℕ`, there exists a single `GINNet` of depth `T` with
`eps _ = √2` whose node outputs on every finite simple graph with features in `χ` are in injective
correspondence with `T`-round `1-WL` colors, whose summed readout `ginGraphPool` distinguishes
precisely the graphs distinguished by `T`-round `1-WL` across all graph orders, and whose extracted
node coloring `encGIN (net.eval G x₀)` satisfies the Degree Assumption whenever `1 ≤ T`. -/
theorem exists_ginNet_simulates_oneWL_unbounded.{w₁, w₂} {N : ℕ} (χ : Set (Fin N → ℝ))
    [Countable χ] (T : ℕ) :
    ∃ (net : GINNet N) (φ : OneWLColorType χ T → (Fin net.outDim → ℝ)),
      net.depth = T ∧
      net.outDim = 1 ∧
      (∀ k : Fin net.depth, net.eps k = Real.sqrt 2) ∧
      Function.Injective φ ∧
      (∀ {V : Type w₁} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ),
        ∀ w, net.eval G x₀ w = φ (oneWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T w)) ∧
      (∀ {W : Type w₂} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
        (y₀ : W → Fin N → ℝ) (hy₀ : ∀ z, y₀ z ∈ χ),
        ∀ z, net.eval H y₀ z = φ (oneWLColor H (fun a ↦ ⟨y₀ a, hy₀ a⟩) T z)) ∧
      (∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
        (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
        (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
        (ginGraphPool G net x₀ = ginGraphPool H net y₀ ↔
          oneWLHist G x₀ T = oneWLHist H y₀ T)) ∧
      (1 ≤ T → ∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
        (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ) (w : V) (z : W),
        (∀ a, x₀ a ∈ χ) → (∀ b, y₀ b ∈ χ) →
        encGIN (net.eval G x₀) w = encGIN (net.eval H y₀) z → G.degree w = H.degree z) := by
  classical
  obtain ⟨g, _, hg_inj, hg_msum, hg_step, _, _⟩ := exists_zsqrt2_bilinear_indep_seq
  choose code hcode using fun k : ℕ ↦
    @exists_injective_nat (OneWLColorType χ k) (countable_oneWLColorType inferInstance k)
  let stepVal : ∀ k : ℕ, OneWLColorType χ (k + 1) → ℝ := fun k p ↦
    (1 + Real.sqrt 2) * g (code k p.1) + (p.2.map (fun c ↦ g (code k c))).sum
  let net := unboundedGINNet χ T g code stepVal
  let φ : OneWLColorType χ T → (Fin net.outDim → ℝ) := fun c _ ↦ g (code T c)
  have hφ_inj : Function.Injective φ :=
    fun c₁ c₂ hc ↦ hcode T (hg_inj (congrFun hc ⟨0, Nat.zero_lt_one⟩))
  have heval₁ : ∀ {V : Type w₁} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ),
      ∀ w, net.eval G x₀ w = φ (oneWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T w) := by
    intro V _ G _ x₀ hx₀ w
    exact unboundedGINNet_evalAt χ T g hg_step code hcode G x₀ hx₀ T le_rfl w
  have heval₂ : ∀ {W : Type w₂} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (y₀ : W → Fin N → ℝ) (hy₀ : ∀ z, y₀ z ∈ χ),
      ∀ z, net.eval H y₀ z = φ (oneWLColor H (fun a ↦ ⟨y₀ a, hy₀ a⟩) T z) := by
    intro W _ H _ y₀ hy₀ z
    exact unboundedGINNet_evalAt χ T g hg_step code hcode H y₀ hy₀ T le_rfl z
  refine ⟨net, φ, rfl, rfl, fun _ ↦ rfl, hφ_inj, heval₁, heval₂, ?_, ?_⟩
  · intro V W _ _ G _ H _ x₀ y₀ hx₀ hy₀
    let x₀' : V → χ := fun w ↦ ⟨x₀ w, hx₀ w⟩
    let y₀' : W → χ := fun z ↦ ⟨y₀ z, hy₀ z⟩
    have hsum₁ : ginGraphPool G net x₀ ⟨0, Nat.zero_lt_one⟩ =
        (((oneWLHist G x₀' T).map (code T)).map g).sum := by
      simp only [ginGraphPool_def, Finset.sum_apply, heval₁ G x₀ hx₀, φ, oneWLHist_def,
        Multiset.map_map, Function.comp_apply]
      rfl
    have hsum₂ : ginGraphPool H net y₀ ⟨0, Nat.zero_lt_one⟩ =
        (((oneWLHist H y₀' T).map (code T)).map g).sum := by
      simp only [ginGraphPool_def, Finset.sum_apply, heval₂ H y₀ hy₀, φ, oneWLHist_def,
        Multiset.map_map, Function.comp_apply]
      rfl
    rw [fun_dim_one_eq_iff (d := net.outDim) rfl, hsum₁, hsum₂, hg_msum,
      (Multiset.map_injective (hcode T)).eq_iff,
      oneWLHist_embUnb G x₀ hx₀ T, oneWLHist_embUnb H y₀ hy₀ T,
      (Multiset.map_injective (embOneWLUnb_injective χ T)).eq_iff]
  · intro hT V W _ _ G _ H _ x₀ y₀ w z hx₀ hy₀ henc
    simp only [encGIN_apply, heval₁ G x₀ hx₀ w, heval₂ H y₀ hy₀ z] at henc
    exact oneWLColor_satisfiesDegreeAssumption G H
      (fun a ↦ (⟨x₀ a, hx₀ a⟩ : χ)) (fun b ↦ (⟨y₀ b, hy₀ b⟩ : χ)) hT w z (hφ_inj henc)

/-! ### Section 2: Unbounded-Order `2-FWL` and `3-WL` Simulation by `PPGNNet` -/

private def embTwoFWLUnb {α : Type*} (S : Set α) :
    (t : ℕ) → TwoFWLColorType S t → TwoFWLColorType α t
  | 0, c => (c.1, c.2.1, c.2.2.1.1, c.2.2.2.1)
  | t + 1, p =>
    (embTwoFWLUnb S t p.1, p.2.map (fun q ↦ (embTwoFWLUnb S t q.1, embTwoFWLUnb S t q.2)))

private lemma embTwoFWLUnb_injective {α : Type*} (S : Set α) (t : ℕ) :
    Function.Injective (embTwoFWLUnb S t) := by
  induction t with
  | zero =>
    rintro ⟨a₁, b₁, ⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨a₂, b₂, ⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ h; cases h; rfl
  | succ t ih =>
    exact fun p q hpq ↦ Prod.ext (ih (congrArg Prod.fst hpq))
      (Multiset.map_injective (fun r₁ r₂ hr ↦
        Prod.ext (ih (congrArg Prod.fst hr)) (ih (congrArg Prod.snd hr))) (congrArg Prod.snd hpq))

private lemma embTwoFWLUnb_twoFWLColor {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Set α) (x₀ : V → α) (hx₀ : ∀ v, x₀ v ∈ S) (t : ℕ) (p : V × V) :
    embTwoFWLUnb S t (twoFWLColor G (fun w ↦ (⟨x₀ w, hx₀ w⟩ : S)) t p) = twoFWLColor G x₀ t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    simp only [twoFWLColor_succ, embTwoFWLUnb, ih, Multiset.map_map, Function.comp_apply]; rfl

private lemma twoFWLHist_embUnb {N : ℕ} {χ : Set (Fin N → ℝ)} {U : Type*} [Fintype U]
    (K : SimpleGraph U) (z₀ : U → Fin N → ℝ) (hz₀ : ∀ u, z₀ u ∈ χ) (T : ℕ) :
    twoFWLHist K z₀ T = (twoFWLHist K (fun u ↦ (⟨z₀ u, hz₀ u⟩ : χ)) T).map (embTwoFWLUnb χ T) := by
  simp only [twoFWLHist_def, Multiset.map_map, Function.comp_apply]
  exact Multiset.map_congr rfl fun q _ ↦ (embTwoFWLUnb_twoFWLColor K χ z₀ hz₀ T q).symm

private noncomputable def unboundedPPGNNet {N : ℕ} (χ : Set (Fin N → ℝ)) (T : ℕ) (g : ℕ → ℝ)
    (code : ∀ k : ℕ, TwoFWLColorType χ k → ℕ)
    (stepVal₂ : ∀ k : ℕ, TwoFWLColorType χ (k + 1) → ℝ × ℝ) : PPGNNet N := by
  classical
  exact PPGNNet.mk T (fun _ ↦ 1) (fun _ ↦ 1)
    (fun x _ ↦
      if h : ∃ c : TwoFWLInit χ, ppgnInitVecOfColor c = x then
        g (code 0 h.choose)
      else 0)
    (fun _ y _ ↦
      if h : ∃ a : ℕ, g a = y 0 then g (2 * h.choose) else 0)
    (fun _ y _ ↦
      if h : ∃ b : ℕ, g b = y 0 then g (2 * h.choose + 1) else 0)
    (fun k z _ ↦
      if h : ∃ p : TwoFWLColorType χ (k.1 + 1), stepVal₂ k.1 p = (z 0, z 1) then
        g (code (k.1 + 1) h.choose)
      else 0)

private lemma unboundedPPGNNet_evalAt {N : ℕ} (χ : Set (Fin N → ℝ)) (T : ℕ) (g : ℕ → ℝ)
    (hg_inj : Function.Injective g)
    (hg_bilin : ∀ M₁ M₂ : Multiset (ℕ × ℕ),
      (M₁.map (fun p ↦ g (2 * p.1) * g (2 * p.2 + 1))).sum =
        (M₂.map (fun p ↦ g (2 * p.1) * g (2 * p.2 + 1))).sum ↔ M₁ = M₂)
    (code : ∀ k : ℕ, TwoFWLColorType χ k → ℕ) (hcode : ∀ k, Function.Injective (code k))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ) (k : ℕ) (hk : k ≤ T) (a b : V) :
    let stepVal₂ := fun m (p : TwoFWLColorType χ (m + 1)) ↦
      (g (code m p.1),
        (p.2.map (fun q ↦ g (2 * code m q.1) * g (2 * code m q.2 + 1))).sum)
    (unboundedPPGNNet χ T g code stepVal₂).evalAt G x₀ k hk a b =
      fun _ ↦ g (code k (twoFWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) k (a, b))) := by
  classical
  intro stepVal₂
  have hstep₂_inj : ∀ m : ℕ, Function.Injective (stepVal₂ m) := by
    intro m p q hpq
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    dsimp only [stepVal₂] at h1 h2
    have hc1 : p.1 = q.1 := hcode m (hg_inj h1)
    have hmap_rew : ∀ M : Multiset (TwoFWLColorType χ m × TwoFWLColorType χ m),
        (M.map (fun r ↦ g (2 * code m r.1) * g (2 * code m r.2 + 1))).sum =
          ((M.map (Prod.map (code m) (code m))).map
            (fun ab : ℕ × ℕ ↦ g (2 * ab.1) * g (2 * ab.2 + 1))).sum :=
      fun M ↦ by simp only [Multiset.map_map, Function.comp_apply]; rfl
    rw [hmap_rew p.2, hmap_rew q.2, hg_bilin] at h2
    exact Prod.ext hc1 (Multiset.map_injective ((hcode m).prodMap (hcode m)) h2)
  let net := unboundedPPGNNet χ T g code stepVal₂
  induction k generalizing a b with
  | zero =>
    ext i; fin_cases i
    dsimp only [PPGNNet.evalAt_zero, unboundedPPGNNet]
    split_ifs with h
    · exact congrArg (fun c ↦ g (code 0 c))
        (ppgnInitVecOfColor_injective (h.choose_spec.trans
          (ppgnInitVecOfColor_twoFWLColor G x₀ hx₀ a b).symm))
    · exact False.elim (h ⟨twoFWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) 0 (a, b),
        ppgnInitVecOfColor_twoFWLColor G x₀ hx₀ a b⟩)
  | succ k ih =>
    let x₀' : V → χ := fun z ↦ ⟨x₀ z, hx₀ z⟩
    let p : TwoFWLColorType χ (k + 1) := twoFWLColor G x₀' (k + 1) (a, b)
    have hphi₁ : ∀ w : V,
        net.phi₁ ⟨k, hk⟩ (net.evalAt G x₀ k (Nat.le_of_lt hk) a w) ⟨0, Nat.zero_lt_one⟩ =
          g (2 * code k (twoFWLColor G x₀' k (a, w))) := fun w ↦ by
      rw [ih (Nat.le_of_lt hk) a w]
      dsimp only [net, unboundedPPGNNet]
      split_ifs with h
      · exact congrArg (fun n ↦ g (2 * n)) (hg_inj h.choose_spec)
      · exact False.elim (h ⟨code k (twoFWLColor G x₀' k (a, w)), rfl⟩)
    have hphi₂ : ∀ w : V,
        net.phi₂ ⟨k, hk⟩ (net.evalAt G x₀ k (Nat.le_of_lt hk) w b) ⟨0, Nat.zero_lt_one⟩ =
          g (2 * code k (twoFWLColor G x₀' k (w, b)) + 1) := fun w ↦ by
      rw [ih (Nat.le_of_lt hk) w b]
      dsimp only [net, unboundedPPGNNet]
      split_ifs with h
      · exact congrArg (fun n ↦ g (2 * n + 1)) (hg_inj h.choose_spec)
      · exact False.elim (h ⟨code k (twoFWLColor G x₀' k (w, b)), rfl⟩)
    let zVec : Fin (1 + 1) → ℝ :=
      Fin.addCases (net.evalAt G x₀ k (Nat.le_of_lt hk) a b)
        (net.matMulBlock ⟨k, hk⟩ (net.evalAt G x₀ k (Nat.le_of_lt hk)) a b)
    have hz0 : zVec 0 = g (code k p.1) := by
      change net.evalAt G x₀ k (Nat.le_of_lt hk) a b ⟨0, Nat.zero_lt_one⟩ = _
      rw [ih (Nat.le_of_lt hk) a b]; rfl
    have hz1 : zVec 1 =
        (p.2.map (fun q ↦ g (2 * code k q.1) * g (2 * code k q.2 + 1))).sum := by
      change (∑ w : V, net.phi₁ ⟨k, hk⟩ (net.evalAt G x₀ k (Nat.le_of_lt hk) a w)
        ⟨0, Nat.zero_lt_one⟩ * net.phi₂ ⟨k, hk⟩ (net.evalAt G x₀ k (Nat.le_of_lt hk) w b)
        ⟨0, Nat.zero_lt_one⟩) = _
      simp only [hphi₁, hphi₂, p, twoFWLColor_succ, Multiset.map_map, Function.comp_apply]
      rfl
    have harg : stepVal₂ k p = (zVec 0, zVec 1) := Prod.ext hz0.symm hz1.symm
    ext i; fin_cases i
    dsimp only [PPGNNet.evalAt_succ, unboundedPPGNNet]
    split_ifs with h
    · exact congrArg (fun q ↦ g (code (k + 1) q))
        (hstep₂_inj k (h.choose_spec.trans harg.symm))
    · exact False.elim (h ⟨p, harg⟩)

/-- **Unbounded-Order PPGN Simulates 2-FWL (and 3-WL)**: for any countable node-feature universe
`χ : Set (Fin N → ℝ)` and round count `T : ℕ`, there exists a single `PPGNNet` of depth `T` whose
pair outputs on every finite simple graph with features in `χ` are in injective correspondence with
`T`-round `2-FWL` pair colors, whose summed readout `ppgnGraphPool` distinguishes precisely the
graphs distinguished by `T`-round `2-FWL` across all graph orders, and which for `T = t + 1`
distinguishes any two graphs distinguished by `t`-round `3-WL`. -/
theorem exists_ppgnNet_simulates_twoFWL_unbounded.{w₁, w₂} {N : ℕ} (χ : Set (Fin N → ℝ))
    [Countable χ] (T : ℕ) :
    ∃ (net : PPGNNet N) (φ : TwoFWLColorType χ T → (Fin net.outDim → ℝ)),
      net.depth = T ∧
      net.outDim = 1 ∧
      Function.Injective φ ∧
      (∀ {V : Type w₁} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ),
        ∀ a b, net.eval G x₀ a b = φ (twoFWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T (a, b))) ∧
      (∀ {W : Type w₂} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
        (y₀ : W → Fin N → ℝ) (hy₀ : ∀ z, y₀ z ∈ χ),
        ∀ a' b', net.eval H y₀ a' b' = φ (twoFWLColor H (fun z ↦ ⟨y₀ z, hy₀ z⟩) T (a', b'))) ∧
      (∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
        (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
        (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
        (ppgnGraphPool G net x₀ = ppgnGraphPool H net y₀ ↔
          twoFWLHist G x₀ T = twoFWLHist H y₀ T)) ∧
      (∀ t : ℕ, T = t + 1 →
        ∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
          (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
          (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
          (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
          threeWLHist G x₀ t ≠ threeWLHist H y₀ t →
          ppgnGraphPool G net x₀ ≠ ppgnGraphPool H net y₀) := by
  classical
  obtain ⟨g, _, hg_inj, hg_msum, _, _, hg_bilin⟩ := exists_zsqrt2_bilinear_indep_seq
  choose code hcode using fun k : ℕ ↦
    @exists_injective_nat (TwoFWLColorType χ k) (countable_twoFWLColorType inferInstance k)
  let stepVal₂ : ∀ k : ℕ, TwoFWLColorType χ (k + 1) → ℝ × ℝ := fun k p ↦
    (g (code k p.1),
      (p.2.map (fun q ↦ g (2 * code k q.1) * g (2 * code k q.2 + 1))).sum)
  let net := unboundedPPGNNet χ T g code stepVal₂
  let φ : TwoFWLColorType χ T → (Fin net.outDim → ℝ) := fun c _ ↦ g (code T c)
  have hφ_inj : Function.Injective φ :=
    fun c₁ c₂ hc ↦ hcode T (hg_inj (congrFun hc ⟨0, Nat.zero_lt_one⟩))
  have heval₁ : ∀ {V : Type w₁} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ),
      ∀ a b, net.eval G x₀ a b = φ (twoFWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T (a, b)) := by
    intro V _ _ G _ x₀ hx₀ a b
    exact unboundedPPGNNet_evalAt χ T g hg_inj hg_bilin code hcode G x₀ hx₀ T le_rfl a b
  have heval₂ : ∀ {W : Type w₂} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (y₀ : W → Fin N → ℝ) (hy₀ : ∀ z, y₀ z ∈ χ),
      ∀ a' b', net.eval H y₀ a' b' = φ (twoFWLColor H (fun z ↦ ⟨y₀ z, hy₀ z⟩) T (a', b')) := by
    intro W _ _ H _ y₀ hy₀ a' b'
    exact unboundedPPGNNet_evalAt χ T g hg_inj hg_bilin code hcode H y₀ hy₀ T le_rfl a' b'
  have hpool_iff : ∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W]
      [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
      (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
      (ppgnGraphPool G net x₀ = ppgnGraphPool H net y₀ ↔
        twoFWLHist G x₀ T = twoFWLHist H y₀ T) := by
    intro V W _ _ _ _ G _ H _ x₀ y₀ hx₀ hy₀
    let x₀' : V → χ := fun w ↦ ⟨x₀ w, hx₀ w⟩
    let y₀' : W → χ := fun z ↦ ⟨y₀ z, hy₀ z⟩
    have hsum₁ : ppgnGraphPool G net x₀ ⟨0, Nat.zero_lt_one⟩ =
        (((twoFWLHist G x₀' T).map (code T)).map g).sum := by
      simp only [ppgnGraphPool_def, Finset.sum_apply, heval₁ G x₀ hx₀, φ]
      rw [← Fintype.sum_prod_type (fun q : V × V ↦ g (code T (twoFWLColor G x₀' T q)))]
      simp only [twoFWLHist_def, Multiset.map_map, Function.comp_apply]
      rfl
    have hsum₂ : ppgnGraphPool H net y₀ ⟨0, Nat.zero_lt_one⟩ =
        (((twoFWLHist H y₀' T).map (code T)).map g).sum := by
      simp only [ppgnGraphPool_def, Finset.sum_apply, heval₂ H y₀ hy₀, φ]
      rw [← Fintype.sum_prod_type (fun r : W × W ↦ g (code T (twoFWLColor H y₀' T r)))]
      simp only [twoFWLHist_def, Multiset.map_map, Function.comp_apply]
      rfl
    rw [fun_dim_one_eq_iff (d := net.outDim) rfl, hsum₁, hsum₂, hg_msum,
      (Multiset.map_injective (hcode T)).eq_iff,
      twoFWLHist_embUnb G x₀ hx₀ T, twoFWLHist_embUnb H y₀ hy₀ T,
      (Multiset.map_injective (embTwoFWLUnb_injective χ T)).eq_iff]
  refine ⟨net, φ, rfl, rfl, hφ_inj, heval₁, heval₂, hpool_iff, ?_⟩
  rintro t rfl V W _ _ _ _ G _ H _ x₀ y₀ hx₀ hy₀ h3 hpool
  exact h3 (twoFWL_refines_threeWL G H x₀ y₀ t ((hpool_iff G H x₀ y₀ hx₀ hy₀).mp hpool))

end Papers.arxiv_2412_17468
