module

public import Mathlib

@[expose] public section

#check And
#check Or
#check Not

-- 没有名为 `Implies` 的常量：蕴含就是函数类型 `→`，`P → Q` 就是 `Implies P Q`。
#check (· → ·)
#check fun (P Q : Prop) => P → Q

-- 也没有 `Proof` 类型：`P : Prop` 本身就是类型，`h : P` 即 `h` 是 `P` 的证明。
-- 证明无关性：同一命题的任意两个证明在定义上相等。
#check fun (P : Prop) => P
#check proof_irrel_heq

-- 蕴含写成函数类型，证明就是函数应用，所以肯定前件不需要 `axiom`：
theorem modus_ponens (p q : Prop) : (p → q) → p → q :=
  fun h hp => h hp

-- 也可以把参数直接写进签名里，读起来更像「若 p→q 且 p，则 q」
theorem modus_ponens' (p q : Prop) (h : p → q) (hp : p) : q := h hp

#check @modus_ponens
#check @modus_ponens'

/-! ## 合取 `∧` 与析取 `∨` 的交换 -/

-- 两个例子都把假设直接写进签名里，所以证明体不用再写 `fun h => …`。
-- 整个 `example` 的类型就是
--   (p q : Prop) → (h : p ∧ q) → q ∧ p
-- 即「给定任意两个命题和 `p ∧ q` 的证明，证明 `q ∧ p`」。

/-
`And` 是一个结构体，`a ∧ b` 的证明就是「`a` 的一个证明 + `b` 的一个证明」：

    structure And (a b : Prop) : Prop
    fields:
      And.left  : a      -- 投影：h.1 / h.left
      And.right : b      -- 投影：h.2 / h.right
    constructor:
      And.intro {a b : Prop} (left : a) (right : b) : a ∧ b

于是证明 `q ∧ p` 只要按 **`q` 在前、`p` 在后** 的顺序把两个分量摆好：

* `h.1`（即 `And.left h`）= `p` 的证明      -- 字段 `left` 在前
* `h.2`（即 `And.right h`）= `q` 的证明     -- 字段 `right` 在后

`⟨x, y⟩` 是**匿名构造子记号**：按期望类型找出结构体的构造子，这里展开成
`And.intro h.2 h.1`。它要求期望类型已知（这里由返回类型 `q ∧ p` 给出），
否则报 `Invalid ⟨...⟩ notation: The expected type of this term could not be determined`。
-/
example (p q : Prop) (h : p ∧ q) : q ∧ p :=
  ⟨h.2, h.1⟩

-- 几种等价写法：
--   example (p q : Prop) (h : p ∧ q) : q ∧ p := And.intro (And.right h) (And.left h)
--   example (p q : Prop) (h : p ∧ q) : q ∧ p := by exact ⟨h.right, h.left⟩
-- 注意别写成 `fun h => ⟨h.2, h.1⟩`：签名里已经有 `h`，再写 `fun h => …` 会遮蔽它，
-- 新的 `h` 类型未定，`⟨…⟩` 推断不出期望类型。

/-
`Or` 是归纳类型，`a ∨ b` 的证明只有两个来源：

    inductive Or : Prop → Prop → Prop
    constructors:
      Or.inl : ∀ {a b : Prop}, a → a ∨ b     -- 走左边：从 `a` 的证明得到 `a ∨ b`
      Or.inr : ∀ {a b : Prop}, b → a ∨ b     -- 走右边：从 `b` 的证明得到 `a ∨ b`
(
 inl = in left = left injection
 inr = in right = right injection
)

消去（分情况讨论）用 `Or.elim`：

    @Or.elim : ∀ {a b c : Prop}, a ∨ b → (a → c) → (b → c) → c

意思是：给定 `a ∨ b` 的证明，和两个分支函数 `a → c`、`b → c`，就能得到 `c`。

`h.elim` 是**点号记法**，等价于把 `h` 塞进第一个显式参数：`h.elim f g` = `Or.elim h f g`。
于是 `h.elim Or.inr Or.inl` 展开为

    @Or.elim p q (Or q p) h (@Or.inr q p) (@Or.inl q p)

* `h : p ∨ q` 给出 `a := p`、`b := q`，返回类型 `c` 由目标确定为 `q ∨ p`；
* 分支一 `p → q ∨ p` 正是 `Or.inr`（把 `p` 放在 `q ∨ p` 的右边）；
* 分支二 `q → q ∨ p` 正是 `Or.inl`（把 `q` 放在 `q ∨ p` 的左边）。

一句话：`∨` 的证明要么来自左边要么来自右边，两个分支互换，`⊢ q ∨ p` 就证好了。
-/
example (p q : Prop) (h : p ∨ q) : q ∨ p :=
  h.elim Or.inr Or.inl

-- 几种等价写法：
--   example (p q : Prop) (h : p ∨ q) : q ∨ p := Or.elim h Or.inr Or.inl
--   example (p q : Prop) (h : p ∨ q) : q ∨ p := by
--     cases h with
--     | inl hp => exact Or.inr hp
--     | inr hq => exact Or.inl hq
--   example (p q : Prop) (h : p ∨ q) : q ∨ p :=
--     match h with
--     | Or.inl hp => Or.inr hp
--     | Or.inr hq => Or.inl hq
-- 另注：`Or.inl` / `Or.inr` 的类型参数是隐式的，单独拿出来类型还不完整（`?m → ?m ∨ ?m`），
-- 要靠期望类型才定得下来。

-- 也可直接用 Mathlib 里的现成结论
#check @And.comm
#check @Or.comm
#check @not_imp_not

-- 否定即「推出假」：`¬ p` 就是 `p → False`
example (p : Prop) : ¬ p → p → False :=
  fun h hp => h hp

/-! ## 弱化：`p → q → p` -/

-- `p → q → p`（箭头右结合，即 `p → (q → p)`）：
-- 给一个 `p` 的证明，再给一个 `q` 的证明，返回前者。证明就是「取第一个、丢掉第二个」。
--
-- `fun hp _ => hp` 里 `_` 是占位符，表示这个参数故意不用；
-- 写成 `fun hp hq => hp` 也能过，但 Lean 会报 unused variable `hq` 的 warning。
--
-- 等价写法：
--   example (p q : Prop) : p → q → p := fun hp _ => hp
--   example (p q : Prop) : p → q → p := fun (hp : p) (_hq : q) => hp
--   example (p q : Prop) (hp : p) (_hq : q) : p := hp
-- 注意 lambda 的 binder 不能省：类型 `p → q → p` 固定了两个参数，
-- `fun hp => hp` 的类型是 `p → p`，对不上。
example (p q : Prop) : p → q → p := fun hp _ => hp

-- 用具体命题看最直观：只要 `2 + 2 = 4` 成立，
-- 不管 `1 = 2` 成立与否，`2 + 2 = 4` 都成立——因为我根本没用到第二个前提。
example : (2 + 2 = 4) → (1 = 2) → (2 + 2 = 4) :=
  fun h _ => h

-- 反过来不行：`p → q → r` 交不出 `r`，因为手里只有 `p` 的证明。
-- 而 `p → q → q`、`q → p → q` 都可以（取第一个、扔第二个）。

-- 「不管给我什么 β，我永远返回 a」是现成的函数 `Function.const`
#check Function.const
-- Function.const {α : Sort u} (β : Sort v) (a : α) : β → α
example (p q : Prop) (hp : p) : q → p := Function.const q hp

-- `by` 模式下同样一件事：引入一个用不到的前提，直接交出原来的证明
example (p q : Prop) (hp : p) : q → p := by
  intro _
  exact hp

-- 和上面的 `modus_ponens` 对照：两行类型都是三个箭头串起来，但含义完全不同。
--   modus_ponens : (p → q) → p → q   第一个参数是函数，必须被调用（`h hp`，两个都用）
--   这里         : p → q → p         两个参数都是命题，第二个必须被忽略（`hp`，扔一个）
-- 名字上的差别：肯定前件的第一个位置是函数类型 `p → q`，弱化的第一个位置只是命题 `p`。

-- 名字的来历（命题逻辑）：
--   弱化 weakening：`p → q → p`——结论不需要的前提，允许你多带一个；
--   重复 contraction：`(p → p → q) → p → q`——同一个前提给两次，用一次就够。
-- 实际用处：手里已有的 `hp : p`，可以在任何「多了一个无关前提」的语境里直接拿来用。


-- 定理版：定理名 `t1`，后面用 `#print` 看它的类型和证明项。
theorem t1 (p q : Prop) : p → q → p := fun hp : p => fun _hq : q => hp
#print t1
#check t1

/-! ## 逆否律：`(¬ q → ¬ p) → p → q` -/

-- 目标：`(¬ q → ¬ p) → p → q`。
-- 思路是反证：要证 `p → q`，先假设 `hp : p`，再反证 `q`——
-- 假设 `hq : ¬ q`，用 `h` 推出 `¬ p`，与 `hp` 矛盾。这就是逆否律。
--
-- 注意：这个方向要经典逻辑（`by_contra` / `em`），直觉主义里证不出来；
-- 反方向 `(p → q) → ¬ q → ¬ p` 直觉主义可证。

-- 1) `by_contra`：把目标 `q` 换成 `False`，同时拿到 `¬ q`
theorem contrapos (p q : Prop) : (¬ q → ¬ p) → p → q := by
  intro h hp
  by_contra hq      -- 目标变成 False，hq : ¬ q
  exact h hq hp     -- h hq : ¬ p，用它打 hp
#print contrapos

-- 2) 项写法：`Classical.byContradiction : (¬ a → False) → a`
example (p q : Prop) : (¬ q → ¬ p) → p → q :=
  fun h hp => Classical.byContradiction (fun hq => h hq hp)

-- 3) 用现成的 `not_imp_not : ¬ a → ¬ b ↔ b → a`（取 a := q、b := p）
example (p q : Prop) (h : ¬ q → ¬ p) : p → q := not_imp_not.mp h

-- 4) 用排中律 `em q : q ∨ ¬ q` 分情况，最贴近自然语言：
--    要么 q 成立；要么 q 不成立，则 h 迫使 ¬ p 成立，和 hp 矛盾。
example (p q : Prop) (h : ¬ q → ¬ p) (hp : p) : q := by
  cases em q with
  | inl hq => exact hq
  | inr hnq => exact absurd hp (h hnq)

-- 反方向是直觉主义可证的：把 `¬ q` 当成函数 `q → False`，一路传下去
example (p q : Prop) : (p → q) → ¬ q → ¬ p :=
  fun h hq hp => hq (h hp)

-- 直觉主义里只能得到双重否定版本
example (p q : Prop) : (¬ q → ¬ p) → ¬ ¬ (p → q) :=
  fun h hnn => hnn (contrapos p q h)

end
