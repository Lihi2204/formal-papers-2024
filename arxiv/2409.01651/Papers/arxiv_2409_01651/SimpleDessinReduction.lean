module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.DessinSurgeryTypeII

/-!
# Reduction of Combinatorial Real Dessins to Simple Dessins (Lemma 3.3)

Formalizes Lemma 3.3 of `arXiv:2409.01651v1`: any combinatorial real
dessin d'enfant whose special vertices outside an exceptional real vertex set `exc ⊆ V_real \ J`
have valencies divisible by `2 * m` (`m > 0`) can be deformed via Type (I) vertex-splitting
surgeries and Type (II) boundary-interior contractions into a combinatorial real dessin that is
simple with respect to a real open interval `J'`, without decreasing `# J.rVertices` or the sum of
valencies of `r`-vertices in `J`, and preserving the `exc`-weighted counts of `p`- and
`q`-vertices, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01651

open Finset

/-- Lemma 3.3: if every non-exceptional special vertex of `Γ` has
degree divisible by `2 * m` (`m > 0`), with `exc ⊆ V_real \ J`, there exist a combinatorial real
dessin `Γ'` and a real open interval `J'` such that `Γ'` is simple w.r.t. `J'` of
multiplicity `m`, preserving `r`-count and `r`-degree sum from `J` (`≤`), and matching the
`exc`-weighted `p`- and `q`-vertex counts. -/
theorem exists_simpleWrt_of_dvd_special_degrees (Γ : CombinatorialDessin.{0})
    (J : Γ.RealInterval) (exc : Finset Γ.G.Vertex) (m : ℕ) (hm : 0 < m)
    (hexc : ∀ v ∈ exc, Γ.IsRealVertex v ∧ v ∉ J.verts)
    (hdvd : ∀ v : Γ.G.Vertex, Γ.IsSpecial v → v ∉ exc → 2 * m ∣ Γ.G.vertexDegree v) :
    ∃ (Γ' : CombinatorialDessin.{0}) (J' : Γ'.RealInterval),
      Γ'.IsSimpleWrt J' m ∧
        J.rVertices.card ≤ J'.rVertices.card ∧
        (∑ v ∈ J.rVertices, Γ.G.vertexDegree v) ≤
          (∑ v ∈ J'.rVertices, Γ'.G.vertexDegree v) ∧
        (Γ'.labeledVertices .p).card = Γ.weightedLabelCount exc m .p ∧
        (Γ'.labeledVertices .q).card = Γ.weightedLabelCount exc m .q := by
  obtain ⟨S₀, hr0, hs0, hp0, hq0⟩ := exists_initial_validState Γ J exc m hm hexc hdvd
  obtain ⟨S₁, hrel₁, hint₁⟩ := normalizeTypeI S₀
  obtain ⟨S₂, hrel₂, hint₂, hbdry₂, hnoII₂⟩ := reduceTypeII S₁ hint₁
  obtain ⟨hsimple, hp₂, hq₂⟩ := validState_toSimpleWrt S₂ hint₂ hbdry₂ hnoII₂
  obtain ⟨hr₂, hs₂⟩ := S₂.JB.toRealInterval_rVertices
  rcases (ValidState.StepRel_def S₀ S₂).mp (hrel₁.trans hrel₂) with ⟨hr12, hs12, hp12, hq12⟩
  exact ⟨S₂.H.toCombinatorialDessin, S₂.JB.toRealInterval, hsimple,
    hr0 ▸ hr₂ ▸ hr12, hs0 ▸ hs₂ ▸ hs12,
    hp₂.trans (hp12.trans hp0), hq₂.trans (hq12.trans hq0)⟩

end Papers.arxiv_2409_01651
