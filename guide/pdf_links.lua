-- Keep local research links usable when the PDF is opened outside the checkout.
local baseline = '27c546d45036738731a2209d131194b2eab386c1'
local guide_snapshot = 'dd643807f1d30588ef2a297b32fbe8d7871eb0bd'
local reading_snapshot = '2a79853d42f3c49bfbbd39df0c18b5dfff6726b8'
local odd_snapshot = 'ca2702028afdc42754093bd5ed76701e643a99aa'
local three_snapshot = '35ce50239e2dd123078e3422325a24625c10479d'
local adjacent_snapshot = '7cddb9cc43cb0860512f42ffeaeaaf0adc067ea6'
local live = {['README.md']=true,['CONTINUATION.md']=true,['AGENTS.md']=true,
              ['research_directions/BRANCHES.md']=true,['research_report/README.md']=true}
local function normalize(path)
  local parts = {}
  for part in path:gmatch('[^/]+') do
    if part=='..' then table.remove(parts)
    elseif part~='.' then table.insert(parts,part) end
  end
  return table.concat(parts,'/')
end
function Link(el)
  local label=pandoc.utils.stringify(el.content)
  if #label>=30 and not label:match('%s') and not label:match('[\128-\255]') then
    el.content={pandoc.RawInline('latex','\\nolinkurl{'..label..'}')}
  end
  if el.target:match('^[A-Za-z][A-Za-z0-9+.-]*:') or el.target:sub(1,1)=='#' then return el end
  local path,fragment=el.target:match('^([^#]*)(.*)$')
  local kind=path:sub(-1)=='/' and 'tree/' or 'blob/'
  path=normalize('guide/'..path)
  local ref=baseline
  if path:match('^research_directions/odd%-landing%-2026%-12%-12/') or
     path:match('^lean/Collatz/Odd') or path=='lean/Collatz/ClassImage.lean' or
     path=='lean/Collatz/SingleClass.lean' or path=='lean/Collatz/Direct.lean' or
     path=='lean/CheckOdd.lean' or path=='lean/odd_verification.txt' then
    ref=odd_snapshot
  elseif path:match('^research_directions/three%-halvings%-2026%-12%-12/') or
     path:match('^lean/Collatz/Three') or path:match('^lean/Collatz/Delete') or
     path=='lean/Collatz/Retained.lean' or path=='lean/CheckThree.lean' or
     path=='lean/three_verification.txt' then
    ref=three_snapshot
  elseif path:match('^research_directions/adjacent%-runs%-2026%-12%-12/') or
     path:match('^lean/Collatz/Adjacent') or path=='lean/Collatz/FourHalves.lean' or
     path=='lean/CheckAdjacent.lean' or path=='lean/adjacent_verification.txt' then
    ref=adjacent_snapshot
  elseif path:match('^research_directions/related%-work%-notes%-2026%-12%-12/') then
    ref=reading_snapshot
  elseif path:match('^guide/') then
    ref=guide_snapshot
  elseif live[path] then ref='main' end
  el.target='https://github.com/vkuncak/collatz/'..kind..ref..'/'..path..fragment
  return el
end
function Header(el)
  if el.level==1 then
    local s=pandoc.utils.stringify(el.content):lower()
    s=s:gsub('[^%w%s%-_]',''):gsub('%s+','-')
    el.identifier=s
  end
  local title = pandoc.utils.stringify(el.content)
  if el.level==2 and (title:match('^4%.2[678]%.') or title:match('^5%.14%.') or title:match('^6%.12%.') or title:match('^6%.1[678]%.')) then
    return {pandoc.RawBlock('latex','\\Needspace{36\\baselineskip}'),el}
  end
  if el.level==2 and title:match('^11%.') then
    return {pandoc.RawBlock('latex','\\Needspace{8\\baselineskip}'),el}
  end
  return el
end

function Code(el)
  return pandoc.RawInline('latex','{\\small\\ttfamily\\nolinkurl{'..el.text..'}}')
end
function Pandoc(doc)
  local blocks={}
  local skip=false
  for _,b in ipairs(doc.blocks) do
    if b.t=='Header' and b.level==2 and pandoc.utils.stringify(b.content)=='Reading map' then
      skip=true
    elseif skip and b.t=='Header' and b.level==1 then
      skip=false
      table.insert(blocks,b)
    elseif not skip then
      table.insert(blocks,b)
    end
  end
  doc.blocks=blocks
  return doc
end

function Para(el)
  local text=pandoc.utils.stringify(el.content)
  if text:match('^Now set y =') or text:match('^Now set y=') then
    return {pandoc.RawBlock('latex','\\Needspace{10\\baselineskip}'),el}
  end
  if text:match('^Theorem S42') then
    return {pandoc.RawBlock('latex','\\Needspace{26\\baselineskip}'),el}
  end
  if text:match('^Theorem S37') or text:match('^Why the order matters') then
    return {pandoc.RawBlock('latex','\\Needspace{16\\baselineskip}'),el}
  end
  if text:match('^A circle rotation with positive error') then
    return {pandoc.RawBlock('latex','\\Needspace{21\\baselineskip}'),el}
  end
  if text:match('^A valid pointwise criterion uses') then
    return {pandoc.RawBlock('latex','\\Needspace{13\\baselineskip}'),el}
  end
  if pandoc.utils.stringify(el.content):match('^Theorem E19') then
    return {pandoc.RawBlock('latex','\\Needspace{15\\baselineskip}'),el}
  end
  return el
end

-- Keep the executable example and its output on the same page.
function CodeBlock(el)
  if el.text:match('^import Collatz%.Sparse') then
    return {pandoc.RawBlock('latex','\\Needspace{10\\baselineskip}'),el}
  end
  return el
end
