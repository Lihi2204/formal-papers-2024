module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ColoredGraphEnc
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputPrefix
import Mathlib.Tactic.Linarith

/-!
# Tape-Prefix Indistinguishability Adversaries

This module supplies unconditional sublinear lower-bound tools for graph problems on native
multi-tape Turing machines:
* `take_encGraph_eq_of_vertices_prefix` and `take_encColoredGraph_eq_of_prefix`: graphs sharing a
  vertex (or colored-vertex) prefix `P` agree on a `2 * P.length`-bit encoding prefix.
* `not_computableInTimeO_of_prefix_sep` and `not_decidableInTimeO_of_prefix_sep`: deterministic
  prefix-indistinguishability adversaries via `Turing.MultiTapeTM.matches_runFrom_append`.
* `not_solvesWithErrorInTimeO_of_len_gt`: randomized input-length adversary for
  `SolvesWithErrorInTimeO`.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing Turing.MultiTapeTM

private theorem frame_append_eq (x y : List Bool) :
    frame (x ++ y) = x.flatMap (fun b => [true, b]) ++ frame y := by
  simp only [frame, List.flatMap_append, List.append_assoc]

private theorem length_flatMap_pair (x : List Bool) :
    (x.flatMap (fun b => [true, b])).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [ih]; omega

/-- Two `Cslib.Complexity.Graph` instances whose `vertices` share a prefix `P` agree on a prefix
of length `2 * P.length` in `encGraph`. -/
theorem take_encGraph_eq_of_vertices_prefix {G₁ G₂ : Cslib.Complexity.Graph}
    {P R₁ R₂ : List ℕ} (h1 : G₁.vertices = P ++ R₁) (h2 : G₂.vertices = P ++ R₂) :
    (encGraph G₁).take (2 * P.length) = (encGraph G₂).take (2 * P.length) ∧
      2 * P.length ≤ (encGraph G₁).length ∧ 2 * P.length ≤ (encGraph G₂).length := by
  have henc (G : Cslib.Complexity.Graph) {R : List ℕ} (hV : G.vertices = P ++ R) :
      encGraph G = (encList encNat P).flatMap (fun b => [true, b]) ++
        (frame (encList encNat R) ++ encList (encPair encNat encNat) G.edges) := by
    rw [encGraph_apply, hV, encPair_apply, encList_append, frame_append_eq, List.append_assoc]
  rw [henc G₁ h1, henc G₂ h2]
  have hlen : 2 * P.length ≤ ((encList encNat P).flatMap (fun b => [true, b])).length := by
    rw [length_flatMap_pair]
    have := length_le_length_encList encNat P
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [List.take_append_of_le_length hlen, List.take_append_of_le_length hlen]
  · rw [List.length_append]; omega
  · rw [List.length_append]; omega

/-- Two `EncColoredGraph` instances whose `coloredVertices` share a prefix `P` agree on a prefix
of length `2 * P.length` in `encColoredGraph`. -/
theorem take_encColoredGraph_eq_of_prefix {G₁ G₂ : EncColoredGraph}
    {P R₁ R₂ : List (ℕ × ℕ)} (h1 : G₁.coloredVertices = P ++ R₁)
    (h2 : G₂.coloredVertices = P ++ R₂) :
    (encColoredGraph G₁).take (2 * P.length) = (encColoredGraph G₂).take (2 * P.length) ∧
      2 * P.length ≤ (encColoredGraph G₁).length ∧ 2 * P.length ≤ (encColoredGraph G₂).length := by
  have henc (G : EncColoredGraph) {R : List (ℕ × ℕ)} (hV : G.coloredVertices = P ++ R) :
      encColoredGraph G =
        (encList (encPair encNat encNat) P).flatMap (fun b => [true, b]) ++
          (frame (encList (encPair encNat encNat) R) ++
            encList (encPair encNat encNat) G.edges) := by
    rw [encColoredGraph_apply, hV, encPair_apply, encList_append, frame_append_eq,
      List.append_assoc]
  rw [henc G₁ h1, henc G₂ h2]
  have hlen : 2 * P.length ≤
      ((encList (encPair encNat encNat) P).flatMap (fun b => [true, b])).length := by
    rw [length_flatMap_pair]
    have := length_le_length_encList (encPair encNat encNat) P
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [List.take_append_of_le_length hlen, List.take_append_of_le_length hlen]
  · rw [List.length_append]; omega
  · rw [List.length_append]; omega

/-- **Deterministic prefix-separation adversary**: if for every constant `M`, there exist inputs
`a₁, a₂` with `f a₁ ≠ f a₂` whose encodings share a prefix of length `L > M * T a₁ + M`, then
`f` is not `ComputableInTimeO` within time `T`. -/
theorem not_computableInTimeO_of_prefix_sep {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {T : α → ℝ}
    (hT : ∀ a, 0 ≤ T a)
    (hsep : ∀ M : ℕ, ∃ a₁ a₂ : α, ∃ L : ℕ,
      (encIn a₁).take L = (encIn a₂).take L ∧
      L ≤ (encIn a₁).length ∧ L ≤ (encIn a₂).length ∧
      (M : ℝ) * T a₁ + M < L ∧ f a₁ ≠ f a₂) :
    ¬ ComputableInTimeO f encIn encOut T := by
  rintro ⟨c, t, s, ht, k, State, hfin, tm, htm⟩
  obtain ⟨a₁, a₂, L, htake, hL1, hL2, hlt, hne⟩ := hsep (max c 1)
  have ht1_le : t a₁ ≤ L := by
    have hc_le : (c : ℝ) ≤ (max c 1 : ℕ) := by exact_mod_cast le_max_left c 1
    have h1 : (t a₁ : ℝ) ≤ c * T a₁ + c := ht a₁
    have h2 : (c : ℝ) * T a₁ + c ≤ (max c 1 : ℕ) * T a₁ + (max c 1 : ℕ) := by
      have := mul_le_mul_of_nonneg_right hc_le (hT a₁)
      linarith
    have h3 : (t a₁ : ℝ) < L := lt_of_le_of_lt (h1.trans h2) hlt
    exact_mod_cast h3.le
  set p := (encIn a₁).take L
  have hp_len : p.length = L := by simp [p, hL1]
  have he1 : encIn a₁ = p ++ (encIn a₁).drop L := (List.take_append_drop L (encIn a₁)).symm
  have he2 : encIn a₂ = p ++ (encIn a₂).drop L := by
    rw [show p = (encIn a₂).take L from htake]
    exact (List.take_append_drop L (encIn a₂)).symm
  have m1 := tm.matches_runFrom_append p ((encIn a₁).drop L) (by omega : t a₁ ≤ p.length)
  have m2 := tm.matches_runFrom_append p ((encIn a₂).drop L) (by omega : t a₁ ≤ p.length)
  have hr1 := (htm a₁).runFrom_of_le le_rfl
  rw [he1] at hr1
  have hhalt_p : (tm.runFrom (tm.initCfg p) (t a₁)).state = none :=
    m1.state.trans hr1.1
  have hhalt2 : (tm.runFrom (tm.initCfg (p ++ (encIn a₂).drop L)) (t a₁)).Halted :=
    m2.state.symm.trans hhalt_p
  have hout2_t1 : (tm.runFrom (tm.initCfg (p ++ (encIn a₂).drop L)) (t a₁)).output =
      encOut (f a₁) :=
    m2.output.symm.trans (m1.output.trans hr1.2)
  set J := max (t a₁) (t a₂)
  have hout_J1 : (tm.runFrom (tm.initCfg (encIn a₂)) J).output = encOut (f a₁) := by
    rw [he2, MultiTapeTM.runFrom_eq_of_halt tm _ (le_max_left _ _) hhalt2, hout2_t1]
  have hout_J2 : (tm.runFrom (tm.initCfg (encIn a₂)) J).output = encOut (f a₂) :=
    ((htm a₂).runFrom_of_le (le_max_right _ _)).2
  exact hne (encOut.injective (hout_J1.symm.trans hout_J2))

/-- **Decision prefix-separation adversary** derived from `not_computableInTimeO_of_prefix_sep`. -/
theorem not_decidableInTimeO_of_prefix_sep {α : Type*} {A : Set α}
    {encIn : α ↪ List Bool} {T : α → ℝ}
    (hT : ∀ a, 0 ≤ T a)
    (hsep : ∀ M : ℕ, ∃ a₁ a₂ : α, ∃ L : ℕ,
      (encIn a₁).take L = (encIn a₂).take L ∧
      L ≤ (encIn a₁).length ∧ L ≤ (encIn a₂).length ∧
      (M : ℝ) * T a₁ + M < L ∧ (a₁ ∈ A ↔ a₂ ∉ A)) :
    ¬ DecidableInTimeO A encIn T := by
  rw [decidableInTimeO_iff_exists_computableInTimeO]
  rintro ⟨g, hgA, hg⟩
  refine not_computableInTimeO_of_prefix_sep hT (fun M => ?_) hg
  obtain ⟨a₁, a₂, L, htake, hL1, hL2, hlt, hiff⟩ := hsep M
  refine ⟨a₁, a₂, L, htake, hL1, hL2, hlt, fun heq => ?_⟩
  have h1 : a₁ ∈ A ↔ a₂ ∈ A := by rw [hgA a₁, hgA a₂, heq]
  tauto

/-- **Randomized length adversary**: any `SolvesWithErrorInTimeO` solver reads at least
`(enc a).length` bits in its time charge, ruling out `O(T a)` whenever `(enc a).length`
outgrows `T a`. -/
theorem not_solvesWithErrorInTimeO_of_len_gt {α : Type} {Q : PromiseProblem α}
    {enc : α ↪ List Bool} {E : ErrorModel} {T : α → ℝ}
    (hT : ∀ a, 0 ≤ T a)
    (hgt : ∀ M : ℕ, ∃ a : α, (M : ℝ) * T a + M < (enc a).length) :
    ¬ SolvesWithErrorInTimeO Q enc E T := by
  rintro ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c, _, _, ht, _, _⟩
  obtain ⟨a, ha⟩ := hgt (max c 1)
  have hbound := ht a (List.replicate (ℓ a) false) (List.length_replicate ..)
  have hc_le : (c : ℝ) ≤ (max c 1 : ℕ) := by exact_mod_cast le_max_left c 1
  have h1 : ((enc a).length : ℝ) ≤ c * T a + c := by
    have : ((enc a).length : ℝ) ≤
        ((enc a).length + Tℓ a + Tv (a, List.replicate (ℓ a) false) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (Tℓ a),
        Nat.cast_nonneg (α := ℝ) (Tv (a, List.replicate (ℓ a) false))]
    linarith
  have h2 : (c : ℝ) * T a + c ≤ (max c 1 : ℕ) * T a + (max c 1 : ℕ) := by
    have := mul_le_mul_of_nonneg_right hc_le (hT a)
    linarith
  linarith

end Papers.arxiv_2407_07051
