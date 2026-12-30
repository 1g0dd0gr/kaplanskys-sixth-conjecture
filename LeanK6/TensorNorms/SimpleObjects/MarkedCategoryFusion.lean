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
public import LeanK6.TensorNorms.SimpleObjects.MarkedCategoryRigid
public import LeanK6.TensorNorms.FusionNorms.Words

@[expose] public section
noncomputable section

namespace LeanK6.Structure.Shape.WordCategory
open LeanK6.Rigidity LeanK6.Tree LeanK6.Tree.WordRoute LeanK6.Exhaust
open LeanK6.Statements.Fusion LeanK6.Power.Half.Double.Fus
open CategoryTheory MonoidalCategory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
attribute [local implicit_reducible] copies Copies.singleton Copies.together

variable {S K : Type} [Field K] [Fintype S] [DecidableEq S] {D : Shape S} {F : Rules S}
  {y : D.Entry F → K} {h : D.Coherent F y}

section Blocks
variable {X Y Z : WordCategory h}

theorem ext_blocks {f g : X ⟶ Y} (he : ∀ a, block f a = block g a) : f = g :=
  funext he

theorem block_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : S) :
    block (f ≫ g) a = block g a * block f a := rfl

theorem block_id (X : WordCategory h) (a : S) : block (𝟙 X) a = 1 := rfl

theorem block_zero (X Y : WordCategory h) (a : S) : block (0 : X ⟶ Y) a = 0 := rfl

theorem block_smul (r : K) (f : X ⟶ Y) (a : S) : block (r • f) a = r • block f a := rfl

theorem block_sum {I : Type} (s : Finset I) (f : I → (X ⟶ Y)) (a : S) :
    block (∑ i ∈ s, f i) a = ∑ i ∈ s, block (f i) a :=
  map_sum (AddMonoidHom.mk' (fun f : X ⟶ Y => block f a) (fun _ _ => rfl)) f s

instance finite (X Y : WordCategory h) : Module.Finite K (X ⟶ Y) :=
  inferInstanceAs (Module.Finite K (Blocks X Y))

end Blocks

def atom (h : D.Coherent F y) (a : S) : WordCategory h := ⟨.atom a⟩

theorem atom_nonzero (h : D.Coherent F y) (a : S) : 𝟙 (atom h a) ≠ 0 :=
  fun he => atom_ne D F a (K := K) (congrArg (fun f => block f a) he.symm)

theorem atom_scalar (h : D.Coherent F y) (a : S) (f : atom h a ⟶ atom h a) :
    ∃ c : K, f = c • 𝟙 (atom h a) := by
  let i : WordIx D F (.atom a) a := ⟨rfl⟩
  refine ⟨block f a i i, ext_blocks fun e => Matrix.ext fun j k => ?_⟩
  obtain ⟨rfl⟩ := j
  obtain ⟨hk⟩ := k
  rw [block_smul,block_id,Matrix.smul_apply]
  change block f e i i = block f e i i • (1 : Matrix (WordIx D F (.atom e) e) _ K) i i
  rw [Matrix.one_apply_eq,smul_eq_mul,mul_one]

theorem atom_distinct (h : D.Coherent F y) (a b : S) (hab : a ≠ b)
    (f : atom h a ⟶ atom h b) : f = 0 := by
  apply ext_blocks
  intro e
  ext i j
  exact (hab (j.down.symm.trans i.down)).elim

def column (X : WordCategory h) (a : S) (i : WordIx D F X.word a) : atom h a ⟶ X :=
  fun e => Matrix.of fun j z => by
    obtain ⟨rfl⟩ := z
    exact if j = i then 1 else 0

def row (X : WordCategory h) (a : S) (i : WordIx D F X.word a) : X ⟶ atom h a :=
  fun e => Matrix.of fun z j => by
    obtain ⟨rfl⟩ := z
    exact if i = j then 1 else 0

theorem atom_split (X : WordCategory h) :
    ∑ a, ∑ i, X.row a i ≫ X.column a i = 𝟙 X := by
  apply ext_blocks
  intro e
  rw [block_sum,block_id,Fintype.sum_eq_single e]
  · rw [block_sum]
    ext i j
    rw [Matrix.sum_apply]
    simp only [block_comp,Matrix.mul_apply]
    let p : WordIx D F (atom h e).word e := ⟨rfl⟩
    have hsum (i : WordIx D F X.word e) (j k : WordIx D F X.word e) :
        ∑ z, block (X.column e k) e i z * block (X.row e k) e z j =
          (if i = k then 1 else 0) * (if k = j then 1 else 0) := by
      exact Fintype.sum_eq_single p (fun z hn => (hn (by cases z; rfl)).elim)
    simp_rw [hsum]
    simp [Matrix.one_apply]
  · intro a ha
    rw [block_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [block_comp]
    ext j k
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun z _ => (ha z.down.symm).elim

def simples (h : D.Coherent F y) : Simples K (WordCategory h) S where
  obj := Labels.ofSimple (atom h)
  nonzero := atom_nonzero h
  scalar := atom_scalar h
  distinct := atom_distinct h
  split X := by
    let B := copies D F X.word
    refine ⟨fun a => Fintype.card (B.I a), fun a i => X.column a (B.enum a i),
      fun a i => X.row a (B.enum a i), ?_⟩
    refine Eq.trans ?_ X.atom_split
    exact Finset.sum_congr rfl fun a _ => (B.enum a).sum_comp (fun i => X.row a i ≫ X.column a i)

def unitIso (h : D.Coherent F y) : (𝟙_ (WordCategory h)) ≅ atom h D.unit where
  hom e := (1 : Matrix (WordIx D F .unit e) (WordIx D F .unit e) K)
  inv e := (1 : Matrix (WordIx D F .unit e) (WordIx D F .unit e) K)
  hom_inv_id := funext fun _ => Matrix.mul_one _
  inv_hom_id := funext fun _ => Matrix.mul_one _

section Sums

variable {n : ℕ} (X : Fin n → WordCategory h)

def sumObj : WordCategory h := ⟨.sum fun i => (X i).word⟩

def insert (i : Fin n) (a : S) : Matrix (WordIx D F (sumObj X).word a) (WordIx D F (X i).word a) K :=
  Matrix.of fun z j => if z = ⟨i,j⟩ then 1 else 0

def sumCone : Bicone X where
  pt := sumObj X
  π i a := (insert X i a).transpose
  ι i := insert X i
  ι_π := by
    intro i j
    by_cases he : i = j
    · subst j
      rw [dite_eq_left rfl,eqToHom_refl]
      apply ext_blocks
      intro a
      change (insert X i a).transpose * insert X i a = 1
      ext l r
      simp [insert,Matrix.mul_apply,Matrix.one_apply,Function.swap,eq_comm]
      by_cases hr : l = r
      · subst r; simp
      · rw [ite_eq_right hr]
        symm
        apply ite_eq_right
        intro eq
        exact hr (eq_of_heq (Sigma.mk.inj eq).2).symm
    · rw [dite_eq_right he]
      apply ext_blocks
      intro a
      change (insert X j a).transpose * insert X i a = 0
      ext l r
      simp [insert,Matrix.mul_apply,Function.swap]
      exact fun h => he (congrArg Sigma.fst h)

theorem sum_total (a : S) : ∑ i, insert X i a * (insert X i a).transpose = 1 := by
  ext l r
  simp only [Matrix.sum_apply,Matrix.mul_apply,insert,Matrix.of_apply,Matrix.transpose_apply]
  have he := Fintype.sum_sigma (fun z : Σ i, WordIx D F (X i).word a =>
    (if l = z then (1 : K) else 0) * (if r = z then (1 : K) else 0))
  rw [← he]
  simp [Matrix.one_apply]

theorem sum_exists : HasBiproduct X := by
  apply hasBiproduct_of_total (sumCone X)
  apply ext_blocks
  intro a
  rw [block_sum,block_id]
  exact sum_total X a

instance : HasFiniteBiproducts (WordCategory h) where
  out _ := {has_biproduct := sum_exists}

end Sums
end LeanK6.Structure.Shape.WordCategory
end
