-- Keep local research links usable when the PDF is opened outside the checkout.
local baseline = '59b2ffe9185bb72d2fff44e9c85cc4d72f9f7ee2'
local branch = 'research/guide-2026-12-09'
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
  if #label>=30 and not label:match('%s') then
    el.content={pandoc.RawInline('latex','\\nolinkurl{'..label..'}')}
  end
  if el.target:match('^[A-Za-z][A-Za-z0-9+.-]*:') or el.target:sub(1,1)=='#' then return el end
  local path,fragment=el.target:match('^([^#]*)(.*)$')
  local kind=path:sub(-1)=='/' and 'tree/' or 'blob/'
  path=normalize('guide/'..path)
  local ref=baseline
  if path:match('^guide/') then ref=branch elseif live[path] then ref='main' end
  el.target='https://github.com/vkuncak/collatz/'..kind..ref..'/'..path..fragment
  return el
end
function Header(el)
  if el.level==1 then
    local s=pandoc.utils.stringify(el.content):lower()
    s=s:gsub('[^%w%s%-_]',''):gsub('%s+','-')
    el.identifier=s
  end
  if el.level==2 and pandoc.utils.stringify(el.content):match('^11%.') then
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
  if pandoc.utils.stringify(el.content):match('^Theorem E19') then
    return {pandoc.RawBlock('latex','\\Needspace{15\\baselineskip}'),el}
  end
  return el
end
