/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module
public import LeanK6.LinkInvariants.Embeddings.Sweep
public import LeanK6.LinkInvariants.AmbientIsotopy.Sphere

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Spatial

open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.LinkPosition

variable {C : Type*} {n : ℕ}

open Function Set

variable [TopologicalSpace C] [NeZero n] {L : SphereLink C}

structure Band (F : SphereFraming L) (S : Stereo) (h : L.Avoids S) (δ : ℝ)
    (v w : C → Fin n → E3) : Prop extends Polygon v where
  radius : 0 < δ
  path : EmbeddingPath (F.approximation S h v w δ)
  ambient : ∃ A : AmbientIsotopy S3, F.RealizedBy S h v w δ A

variable {F : SphereFraming L} {S : Stereo} {h : L.Avoids S}
  {δ : ℝ} {v w : C → Fin n → E3}

theorem Band.of_path (hn : 3 ≤ n) (r : xyRegular v) (hd : 0 < δ)
    (path : EmbeddingPath (F.approximation S h v w δ))
    (ambient : ∃ A : AmbientIsotopy S3, F.RealizedBy S h v w δ A) : Band F S h δ v w :=
  ⟨⟨hn,r,(F.endpoint_ribbon S h v w δ path).embedded hd.le⟩,hd,path,ambient⟩

namespace Band

variable (b : Band F S h δ v w)

include b in
theorem ribbon_embedded : RibbonEmbedded (fun i => polygonFin (v i)) (fun i => polygonFin (w i)) δ :=
  F.endpoint_ribbon S h v w δ b.path

include b in
theorem transverse (c : C) (k : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![Framing.edgeVector (v c) k, blend (w c k) (w c (k+1)) t] :=
  F.endpoint_transverse S h v w δ b.radius b.path c k ht

private theorem restrict_path {U V X : Type*} [TopologicalSpace U] [CompactSpace U]
    [TopologicalSpace V] [TopologicalSpace X] [T2Space X]
    {f : ℝ → U × V → X} (hp : EmbeddingPath f) (a : V) :
    EmbeddingPath (fun u p => f u (p,a)) := by
  have hc : Continuous (fun p : ℝ × U => f p.1 (p.2,a)) :=
    hp.1.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  refine ⟨hc,fun u hu => ?_⟩
  have hu' : Continuous (fun p : U => f u (p,a)) := hc.comp (continuous_const.prodMk continuous_id)
  exact hu'.isClosedEmbedding fun _ _ e => congrArg Prod.fst ((hp.2 u hu).injective e)

include b in
theorem core_path [Finite C] : EmbeddingPath (L.approximation S h v) := by
  let zero : Icc (-δ) δ := ⟨0,neg_nonpos.mpr b.radius.le,b.radius.le⟩
  have eq : L.approximation S h v =
      fun u (p : Circles C) => F.approximation S h v w δ u (p,zero) := by
    funext u p
    simp only [SphereFraming.approximation,SphereLink.approximation,comp_apply,onBands,zero,
      zero_smul,add_zero]
  rw [eq]
  exact restrict_path b.path zero

def isotopy : AmbientIsotopy S3 := b.ambient.choose

theorem realized : F.RealizedBy S h v w δ b.isotopy := b.ambient.choose_spec

theorem core_track (u : unitInterval) (i : C) (t : ℝ) :
    b.isotopy.flow u (L.approximation S h v 0 (i,(t : AddCircle (1 : ℝ)))) =
      L.approximation S h v u (i,(t : AddCircle (1 : ℝ))) :=
  F.realizes_core S h v w δ b.radius.le b.realized u i t

theorem band_track (u : unitInterval) (c : C) (t : ℝ) (a : Icc (-δ) δ) :
    b.isotopy.flow u
      (S.toSphere (ribbon ((L.project S h).curve c) ((F.project S h).vector c) t a)) =
      S.toSphere (ribbon (deformFin ((L.project S h).curve c) (v c) u)
        (deformFin ((F.project S h).vector c) (w c) u) t a) :=
  F.realizes_band S h v w δ b.realized u c t a

theorem edge_track (c : C) (k : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (a : Icc (-δ) δ) :
    b.isotopy.flow 1
      (S.toSphere (ribbon ((L.project S h).curve c) ((F.project S h).vector c)
        (((k.val : ℝ) + t) / n) a)) =
      S.toSphere (blend (v c k) (v c (k+1)) t + a.val • blend (w c k) (w c (k+1)) t) :=
  F.realizes_polygon S h v w δ b.realized c k ht a

end Band

end LeanK6.Divisibility.Spatial
end

