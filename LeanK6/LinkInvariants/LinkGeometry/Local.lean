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

public import LeanK6.LinkInvariants.LinkGeometry.Slide

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Geometry
open LinkApprox LinkLimit SphericalLinks Framing Regularization LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical ContDiff RealInnerProductSpace
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J : Type*} {l : Filter I} {k : Filter J}
    {C D B : Type} {S : Stereo} {L M : C1Link C E3}

variable [TopologicalSpace I] {N : I → C1Link C E3} {H : ∀ i, LinkApprox.Framing (N i)}

def FieldVaries (H : ∀ i, LinkApprox.Framing (N i)) : Prop :=
  ∀ c, Continuous fun z : I × ℝ => (H z.1).vector c z.2

variable [Finite C]

theorem Vary.slides (h : Vary N) (p : FieldVaries H) (i : I) :
    ∀ᶠ j in 𝓝 i, Slide (H i) (H j) := by
  let P (j : I) (c : C) (a : unitInterval × ℝ) := LinearIndependent ℝ ![
    linearPath (deriv ((N i).curve c)) (deriv ((N j).curve c)) a.1 a.2,
    linearPath ((H i).vector c) ((H j).vector c) a.1 a.2]
  have u : ∀ᶠ j in 𝓝 i, ∀ c, ∀ a ∈ univ ×ˢ Icc (0:ℝ) 1, P j c a := by
    refine eventually_all.mpr fun c => ?_
    apply compact_uniform (isCompact_univ.prod isCompact_Icc)
    intro a _
    let l := 𝓝 i ×ˢ 𝓝 a
    have x : Tendsto (fun y : I × unitInterval × ℝ => y.2.2) l (𝓝 a.2) :=
      (continuous_snd.tendsto a).comp tendsto_snd
    have m : ∀ᶠ y : I × unitInterval × ℝ in l, y.2.1.val ∈ Icc (0 : ℝ) 1 :=
      Eventually.of_forall fun y => y.2.1.property
    have f := (h.tangent c).tendsto (i,a.2)
    have g := (p c).tendsto (i,a.2)
    exact transverse_eventually ((H i).transverse c a.2)
      (tendsto_blend (f.comp (tendsto_const_nhds.prodMk_nhds x))
        (f.comp (tendsto_fst.prodMk_nhds x)) m)
      (tendsto_blend (g.comp (tendsto_const_nhds.prodMk_nhds x))
        (g.comp (tendsto_fst.prodMk_nhds x)) m)
  filter_upwards [h.short i,u] with j b g
  refine ⟨b,fun a c t => ?_⟩
  have v := g c (a,Int.fract t) ⟨trivial,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  simp only [P,periodic_fract (periodic_linearPath (periodic_derivative ((N i).periodic c))
    (periodic_derivative ((N j).periodic c)) a),periodic_fract (periodic_linearPath
      ((H i).periodic c) ((H j).periodic c) a)] at v
  exact v

theorem Vary.eq [PreconnectedSpace I] (h : Vary N) (p : FieldVaries H) (S : Stereo)
    (i j : I) (col : C → D) :
    classOf (liftFrame S (H i)) col = classOf (liftFrame S (H j)) col := by
  apply isPreconnected_univ.induction₂
    (fun i j => classOf (liftFrame S (H i)) col = classOf (liftFrame S (H j)) col)
    _ (fun _ _ _ _ _ _ u v => u.trans v) (fun _ _ _ _ u => u.symm) (mem_univ i) (mem_univ j)
  intro x _
  filter_upwards [(h.slides p x).filter_mono nhdsWithin_le_nhds] with y m
  exact m.eq S col

theorem class_of_eq {L M : SphereLink C} {F : SphereFraming L} {G : SphereFraming M}
    (x : ∀ c t, L.curve c t = M.curve c t) (y : ∀ c t, F.vector c t = G.vector c t)
    (col : C → D) : classOf F col = classOf G col := by
  refine relabel_class (a:=col) (b:=col) (F:=F) (G:=G)
    ⟨Equiv.refl _, fun _ => rfl, fun _ => OrderIso.refl _,fun _ _ => rfl,fun _ => contDiff_id,
      ?_,fun c t => (x c t).symm,fun c t => (y c t).symm⟩
  intro _ t
  change 0 < deriv id t
  simp

theorem return_class {L : SphereLink C} (F : SphereFraming L) (p : L.Avoids S) (col : C → D) :
    classOf (liftFrame S (F.project S p)) col = classOf F col :=
  class_of_eq (fun c t => L.back_project S p c t) (fun c t => F.pull_project S p c t) col

end LeanK6.Divisibility.Geometry
end

