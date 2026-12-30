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
public import LeanK6.SphereIntegrality.FamiliesOfForms.ChooseForm

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}
namespace Data
variable {D : Data A}

variable (D) in
def equation (p : E × ℂ) := (hankel D.n (fun j =>
    A.purePowers D.v p.1 (j+1) - p.2*A.purePowers D.v p.1 j)).det

theorem hol_equation (k : x ∈ D.U) (z : ℂ) : Hol D.equation (x,z) :=
  hol_hankel (fun j => ((hol_pure D.hol (D.sub k) D.v (j+1)).comp
    (f := Prod.fst) (x := (x,z)) Hol.fst).sub (Hol.snd.mul
    ((hol_pure D.hol (D.sub k) D.v j).comp (f := Prod.fst) (x := (x,z)) Hol.fst))) _

theorem equation_iff (k : x ∈ D.good) (z : ℂ) :
    D.equation (x,z) = 0 ↔ ∃ i, A.eval D.v x i = z :=
  support_det (D.card k) k.2 z

theorem hol_root [FiniteDimensional ℂ E] (k : x ∈ D.good) (i : A.ι x) :
    Hol (fun y => A.localξ x i y D.v) x := by
  let u := fun (j : A.ι x) (y : E) => A.localξ x j y D.v
  let c := A.eval D.v x i
  have a (j) : u j x = A.eval D.v x j := by simp only [u,localξ_self,eval]
  have t (j) : ContinuousAt (u j) x := (localξ_cont (D.mem k) j).clm_apply continuousAt_const
  have l (j) : ∀ᶠ r in 𝓝[>] (0:ℝ), j ≠ i → r < dist (u j x) c := by
    by_cases m : j = i
    · exact .of_forall fun _ e => (e m).elim
    have b := dist_pos.mpr (show u j x ≠ c by rw [a]; exact (D.inj k).ne m)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds b)] with r e _ using e
  obtain ⟨R,p,b⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (eventually_all.mpr l)).exists
  have f : Tube D.equation x c R := by
    refine ⟨p,fun z _ => hol_equation k.1 z,?_⟩
    intro z m e
    obtain ⟨j,rfl⟩ := (equation_iff k z).mp e
    have w := mem_sphere.mp m
    by_cases n : j = i
    · subst j
      rw [show A.eval D.v x i = c from rfl,dist_self] at w
      exact p.ne w
    have q := b j n
    rw [a,w] at q
    exact lt_irrefl _ q
  have o (j) : ∀ᶠ y in 𝓝 x, u j y ∈ closedBall c R → j = i := by
    by_cases m : j = i
    · exact .of_forall fun _ _ => m
    filter_upwards [((t j).dist continuousAt_const).eventually (lt_mem_nhds (b j m))]
      with y q w using ((not_le.mpr q) (mem_closedBall.mp w)).elim
  apply f.hol_single (g := u i)
  have v : u i x ∈ ball c R := by rw [a]; exact mem_ball_self p
  filter_upwards [D.open_good.eventually_mem k,f.near,reduce k,eventually_all.mpr o,
      (t i).eventually (isOpen_ball.eventually_mem v)] with y m n r q z
  ext w
  rw [n.disc.mem,Finset.mem_singleton]
  constructor
  · rintro ⟨w₁,w₂⟩
    obtain ⟨j,rfl⟩ := (equation_iff m _).mp w₂
    have e : u (A.classOf x y j) y = A.eval D.v y j := by
      simp only [u,localξ,r,eval]
    rw [← e,q (A.classOf x y j) (by rw [e]; exact w₁)]
  rintro rfl
  exact ⟨ball_subset_closedBall z,(equation_iff m _).mpr ⟨_,rfl⟩⟩

theorem recover (k : x ∈ D.good) (H : A.Values ℂ) (i : A.ι x) :
    fit D.n (A.purePowers D.v x) (A.mixed D.v H x) (A.eval D.v x i) = D.det x * H x i :=
  recover_fit (D.card k) k.2 (H x) i

theorem hol_localξ [FiniteDimensional ℂ E] (k : x ∈ D.good) (i : A.ι x) :
    Hol (A.localξ x i) x := by
  apply Hol.of_apply
  intro w
  apply ((hol_fit (hol_pure D.hol (D.mem k) D.v) (hol_mixed D.hol (D.mem k) D.v w)
    (hol_root k i) D.n).div (D.hol_det k.1) k.2).congr
  filter_upwards [D.open_good.eventually_mem k] with y m
  change fit _ _ _ (A.eval D.v y (A.first x i y)) / D.det y = A.eval w y (A.first x i y)
  rw [recover m,mul_div_cancel_left₀ _ m.2]

theorem branches [FiniteDimensional ℂ E] (k : x ∈ D.good) : Branches A.support x := by
  apply Branches.mk
  · rintro ⟨w,m⟩
    obtain ⟨i,rfl⟩ := support_mem.mp m
    exact ⟨_,hol_localξ k i,A.localξ_self x i,.of_forall fun y => A.support_self y _⟩
  have c (y) (h : y ∈ D.good) : (A.support y).card = D.n := by
    rw [support,Finset.card_image_of_injective _ (A.inj _ (D.mem h)),Finset.card_univ,D.card h]
  exact (D.open_good.eventually_mem k).mono fun _ m => (c _ m).trans (c _ k).symm

end Data
end FormFamily

end Tilt
end SphereIntegrality
end
