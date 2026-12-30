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

public import LeanK6.LinkInvariants.LinkGeometry.Clock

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

variable {f : C → ℝ → E3} {g : B → ℝ → E3}
    {col : C → D} {paint : B → D} {L : C1Link C E3} {M : C1Link B E3}

theorem Good.relabel (p : Good f) (a : C ≃ B) (e : ∀ c, f c = g (a c)) : Good g := by
  have d (b : B) : f (a.symm b) = g b := by rw [e,a.apply_symm_apply]
  refine ⟨fun b => (d b) ▸ p.periodic _,fun b => (d b) ▸ p.smooth _,
    fun b t => (d b) ▸ p.immersed _ t,?_⟩
  intro i j s t h
  rw [← d i,← d j] at h
  obtain ⟨u,v⟩ := p.embedded _ _ _ _ h
  exact ⟨a.symm.injective u,v⟩

variable [Finite C] [Finite B]

theorem kind_relabel (a : C ≃ B) (e : ∀ c, L.curve c = M.curve (a c))
    (p : ∀ c, paint (a c) = col c) (S : Stereo) :
    kind S L col ⊆ kind S M paint := by
  rintro _ ⟨F,rfl⟩
  have d (b : B) : L.curve (a.symm b) = M.curve b := by rw [e,a.apply_symm_apply]
  let G : LinkApprox.Framing M := ⟨fun b => F.vector (a.symm b),fun b => F.periodic _,
    fun b => F.smooth _,fun b t => by rw [← d b]; exact F.transverse _ _⟩
  refine ⟨G,(relabel_class (F:=liftFrame S F) (G:=liftFrame S G) (a:=col) (b:=paint)
    ⟨a,p,fun _ => OrderIso.refl _,fun _ _ => rfl,fun _ => contDiff_id,?_,?_,?_⟩).symm⟩
  · intro c t
    change 0 < deriv id t
    simp
  · intro c t
    change S.back (M.curve (a c) t) = S.back (L.curve c t)
    rw [e c]
  intro c t
  change S.pull (M.curve (a c) t) (F.vector (a.symm (a c)) t) =
    S.pull (L.curve c t) (F.vector c t)
  rw [e c,a.symm_apply_apply]

theorem meaning_sub (a : C ≃ B) (e : ∀ c, f c = g (a c)) (p : ∀ c, paint (a c) = col c)
    (S : Stereo) : meaning S f col ⊆ meaning S g paint := by
  intro X h
  change ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ p : Good (averaging f r), X ∈ kind S p.link col at h
  change ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ p : Good (averaging g r), X ∈ kind S p.link paint
  filter_upwards [h] with r v
  obtain ⟨b,u⟩ := v
  have z (c : C) : averaging f r c = averaging g r (a c) := by simp only [averaging,e c]
  exact ⟨b.relabel a z,kind_relabel a z p S u⟩

theorem meaning_relabel (a : C ≃ B) (e : ∀ c, f c = g (a c)) (p : ∀ c, paint (a c) = col c)
    (S : Stereo) : meaning S f col = meaning S g paint :=
  Subset.antisymm (meaning_sub a e p S) (meaning_sub a.symm
    (fun b => by rw [e,a.apply_symm_apply]) (fun b => by rw [← p,a.apply_symm_apply]) S)

end LeanK6.Divisibility.Geometry
end

