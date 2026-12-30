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

public import LeanK6.LinkInvariants.Strands.Tag

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Strands
open Geometry LinkApprox LinkLimit SphericalLinks
open Set Filter Topology Function
open scoped Classical
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J V W C D B : Type} {σ : Equiv.Perm V}
    {i j : V} {S : Stereo} {p q z w : E3}

open StereoChange Spatial Regularization Framing

def RefineColors : Prop :=
  ∀ {C B D : Type} [Finite C] [Finite B] [Nonempty C] {n m : ℕ} [NeZero n] [NeZero m]
    {v : C → Fin n → E3} {w : B → Fin m → E3} (p : Polygon v) (q : Polygon w)
    (a : C → D) (b : B → D) (h : C → ℤ) (k : B → ℤ), p.link a h = q.link b k →
    ∃ g : B → C, a ∘ g = b ∧ p.link id h = q.link g k

def Sound : Prop :=
  ∀ {C B D : Type} [Finite C] [Finite B] {n m : ℕ} [NeZero n] [NeZero m]
    {v : C → Fin n → E3} {w : B → Fin m → E3} (p : Polygon v) (q : Polygon w)
    (a : C → D) (b : B → D), forget (p.plain a) = forget (q.plain b) →
    Deform (space D) (net v a) (net w b)

variable [Finite C] [Finite B] {L : SphereLink C} {M : SphereLink B}
    {F : SphereFraming L} {G : SphereFraming M} {a : C → D} {b : B → D}

theorem in_chart [TopologicalSpace C] [DiscreteTopology C] (F : SphereFraming L)
    (h : L.Avoids S) (p : S.Positive) :
    ∃ (n : ℕ) (_ : NeZero n) (v w : C → Fin n → E3) (ε δ : ℝ),
      Representative F S h δ v w ε := by
  obtain ⟨δ,_,f⟩ := chart_representatives F S h p
  obtain ⟨n,r,u⟩ := (f.and (eventually_gt_atTop 0)).exists
  let : NeZero n := ⟨u.ne'⟩
  obtain ⟨v,z,g⟩ := exists_regular_nearby (L.project S h).curve n
  let w (i : C) := samplesFin ((F.project S h).vector i) n
  obtain ⟨ε,j⟩ := (r v w z g (fun _ => samplesFin_nearby _ _)).exists
  exact ⟨n,inferInstance,v,w,ε,δ,j⟩

theorem compare_named [Nonempty C] (lift : RefineColors) (sound : Sound)
    (e : canonical (classOf F a) = canonical (classOf G b)) :
    classOf F a = classOf G b := by
  let : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  obtain ⟨S,p,l,m⟩ := chart_pair L M
  obtain ⟨n,_,v,w,t,δ,x⟩ := in_chart F l p
  obtain ⟨k,_,u,z,s,ρ,y⟩ := in_chart G m p
  rw [rep_canonical x p,rep_canonical y p] at e
  obtain ⟨g,rfl,r⟩ := lift x.polygon y.polygon a b _ _ e
  have d := congrArg forget r
  rw [x.polygon.forget,y.polygon.forget] at d
  have h := (sound _ _ _ _ d).closed S
  have f := rep_in_net x id
  rw [h] at f
  have n : names (classOf F id) := bijective_id
  rw [← rep_canonical x p,← rep_canonical y p] at r
  have w := net_rigid y.toFramedRounding f (rep_in_net y g) n r
  exact congrArg (rename a) w

theorem canonical_injective_of (lift : RefineColors) (sound : Sound) (D : Type) :
    Injective (canonical (D:=D)) := by
  intro X Y
  induction X using class_induction with
  | @h C i L F a =>
  induction Y using class_induction with
  | @h B j M G b =>
  intro e
  cases isEmpty_or_nonempty C with
  | inr h => exact compare_named lift sound e
  | inl h =>
    cases isEmpty_or_nonempty B with
    | inr k => exact (compare_named lift sound e.symm).symm
    | inl k =>
      exact relabel_class (F:=F) (G:=G) (a:=a) (b:=b)
        ⟨Equiv.equivOfIsEmpty _ _,fun c => isEmptyElim c,fun c => isEmptyElim c,
          fun c => isEmptyElim c,fun c => isEmptyElim c,fun c => isEmptyElim c,
          fun c => isEmptyElim c,fun c => isEmptyElim c⟩

end LeanK6.Divisibility.Strands
end

