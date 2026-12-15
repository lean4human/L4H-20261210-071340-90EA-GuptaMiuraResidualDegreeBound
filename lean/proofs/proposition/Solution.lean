-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Geometry.MiuraResolution

open D5.S3.Combinatorics.Geometry
open MiuraResidualCount

private theorem gupta_miura_canonical_height_iff {m n : ℕ}
    (h : GuptaMiura.Cell m n → ℤ) :
    GuptaMiura.IsCanonicalHeight h ↔ MiuraHeightEnvelope.IsCanonicalHeight h := by
  simp only [GuptaMiura.IsCanonicalHeight, MiuraHeightEnvelope.IsCanonicalHeight,
    GuptaMiura.IsHeight, MiuraHeightEnvelope.IsHeight, GuptaMiura.adj,
    MiuraHeightEnvelope.adj, GuptaMiura.gdist, MiuraHeightEnvelope.gdist]

private theorem gupta_miura_minima_eq {m n : ℕ} (h : GuptaMiura.Cell m n → ℤ) :
    GuptaMiura.minima h = minima h := by
  classical
  apply Finset.ext
  intro p
  simp only [GuptaMiura.minima, minima, Finset.mem_filter, Finset.mem_univ, true_and,
    GuptaMiura.IsStrictLocalMin, MiuraHeightEnvelope.IsStrictLocalMin,
    GuptaMiura.adj, MiuraHeightEnvelope.adj, GuptaMiura.gdist, MiuraHeightEnvelope.gdist]

private theorem gupta_miura_maxima_eq {m n : ℕ} (h : GuptaMiura.Cell m n → ℤ) :
    GuptaMiura.maxima h = maxima h := by
  classical
  apply Finset.ext
  intro p
  simp only [GuptaMiura.maxima, maxima, Finset.mem_filter, Finset.mem_univ, true_and,
    GuptaMiura.IsStrictLocalMax, MiuraHeightEnvelope.IsStrictLocalMax,
    GuptaMiura.adj, MiuraHeightEnvelope.adj, GuptaMiura.gdist, MiuraHeightEnvelope.gdist]

private theorem gupta_miura_share_side_iff {m n : ℕ} (h : GuptaMiura.Cell m n → ℤ) :
    GuptaMiura.MinimaShareSide h ↔
      ∃ side : Side, AllOnSide
        (fun p : GuptaMiura.Cell m n => ((p.1.val : ℤ) + 1, (p.2.val : ℤ) + 1))
        (minima h) (m : ℤ) (n : ℤ) side := by
  simp only [GuptaMiura.MinimaShareSide, gupta_miura_minima_eq h]
  constructor
  · rintro (ht | hb | hl | hr)
    · exact ⟨.top, ht⟩
    · exact ⟨.bottom, hb⟩
    · exact ⟨.left, hl⟩
    · exact ⟨.right, hr⟩
  · rintro ⟨side, hs⟩
    cases side with
    | top => exact Or.inl hs
    | bottom => exact Or.inr (Or.inl hs)
    | left => exact Or.inr (Or.inr (Or.inl hs))
    | right => exact Or.inr (Or.inr (Or.inr hs))

private theorem gupta_miura_residual_iff {a b m n : ℕ} (h : GuptaMiura.Cell m n → ℤ) :
    GuptaMiura.Residual a b h ↔ Residual a b h := by
  simp only [GuptaMiura.Residual, Residual, gupta_miura_canonical_height_iff h,
    gupta_miura_minima_eq h, gupta_miura_maxima_eq h, gupta_miura_share_side_iff h]

private theorem gupta_miura_count_eq (a b m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    GuptaMiura.residualCount a b m n = residualCount a b m n hm hn := by
  classical
  let residuals := (residual_finite a b hm hn).toFinset
  let e : {h : GuptaMiura.Cell m n → ℤ // GuptaMiura.Residual a b h} ≃ ↥residuals :=
    { toFun := fun h => ⟨h.1, by
        simpa only [residuals, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using
          (gupta_miura_residual_iff h.1).1 h.2⟩
      invFun := fun h => ⟨h.1, (gupta_miura_residual_iff h.1).2 (by
        simpa only [residuals, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using h.2)⟩
      left_inv := fun h => Subtype.ext (rfl : h.1 = h.1)
      right_inv := fun h => Subtype.ext (rfl : h.1 = h.1) }
  calc
    GuptaMiura.residualCount a b m n = Nat.card ↥residuals := Nat.card_congr e
    _ = residuals.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = residualCount a b m n hm hn := rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro d a b hd ha hb hab hord
  obtain ⟨p, hpdeg, hpeval⟩ :=
    D5.S3.Combinatorics.Geometry.MiuraResolution.result d a b hd ha hb hab hord
  refine ⟨p, hpdeg, ?_⟩
  intro m n hm hn
  rw [gupta_miura_count_eq a b m n (by omega) (by omega)]
  exact hpeval m n hm hn
